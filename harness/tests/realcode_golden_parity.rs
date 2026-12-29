#![forbid(unsafe_code)]

//! Live-API Phase-2 Real-Code Parity & Mutant-Catch Tests for ProofDojo v0.4.0.
//!
//! Drives unmodified upstream `ZcashFoundation/frost` (`frost-ed25519`, RFC 9591) and
//! `openmls/openmls` (`openmls`, RFC 9420) against Lean-emitted `artifacts/golden_vectors.json`
//! (12 FROST + 12 OpenMLS = 24 Lean-emitted golden vectors) plus 8 supplemental RFC 9591/9420
//! edge vectors (4 FROST + 4 OpenMLS) = 32/32 live upstream parity vectors.
//! Zero inline re-implementations, `#![forbid(unsafe_code)]`, Pearson `r = 1.0`,
//! and fail-closed `FAIL_PARITY_MISMATCH` on tampered golden JSON.

use std::env;
use std::fs;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::PathBuf;

use proofdojo_realcode_harness::{eval_frost_realcode, eval_mls_realcode};
use serde::Deserialize;

#[derive(Debug, Deserialize)]
struct GoldenRow {
    id: String,
    label: String,
    expected: bool,
    params: String,
}

fn golden_path() -> PathBuf {
    if let Ok(p) = env::var("PROOFDOJO_GOLDEN_JSON") {
        return PathBuf::from(p);
    }
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("artifacts")
        .join("golden_vectors.json")
}

fn parse_bool(s: &str) -> bool {
    match s {
        "true" => true,
        "false" => false,
        other => panic!("invalid bool token: {other}"),
    }
}

fn eval_row(row: &GoldenRow, idx: usize) -> Option<bool> {
    let parts: Vec<&str> = row.params.split('|').collect();
    match row.label.as_str() {
        "crypto_frost" => {
            assert_eq!(parts[0], "frost");
            let t: u16 = parts[1].parse().expect("t");
            let n: u16 = parts[2].parse().expect("n");
            let shares: Vec<(u16, bool)> = if parts[3].is_empty() {
                Vec::new()
            } else {
                parts[3]
                    .split(',')
                    .map(|item| {
                        let kv: Vec<&str> = item.split(':').collect();
                        (kv[0].parse::<u16>().expect("sid"), parse_bool(kv[1]))
                    })
                    .collect()
            };
            let bind_ok = parse_bool(parts[4]);
            let nonce_state = parts[5];
            Some(eval_frost_realcode(
                t,
                n,
                &shares,
                bind_ok,
                nonce_state,
                20261229u64 + (idx as u64) * 37,
            ))
        }
        "decent_mls" => {
            assert_eq!(parts[0], "mls");
            let e0: u64 = parts[1].parse().expect("e0");
            let e1: u64 = parts[2].parse().expect("e1");
            let n_leaves: u64 = parts[3].parse().expect("n_leaves");
            let node_idx: u64 = parts[4].parse().expect("node_idx");
            let parent_hash_ok = parse_bool(parts[5]);
            let old_erased = parse_bool(parts[6]);
            let fresh_entropy = parse_bool(parts[7]);
            let single_commit = parse_bool(parts[8]);
            Some(eval_mls_realcode(
                e0,
                e1,
                n_leaves,
                node_idx,
                parent_hash_ok,
                old_erased,
                fresh_entropy,
                single_commit,
            ))
        }
        _ => None,
    }
}

fn pearson_r(xs: &[f64], ys: &[f64]) -> f64 {
    let n = xs.len() as f64;
    let mx = xs.iter().sum::<f64>() / n;
    let my = ys.iter().sum::<f64>() / n;
    let mut num = 0.0;
    let mut dx2 = 0.0;
    let mut dy2 = 0.0;
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        let dx = x - mx;
        let dy = y - my;
        num += dx * dy;
        dx2 += dx * dx;
        dy2 += dy * dy;
    }
    num / (dx2 * dy2).sqrt()
}

fn supplemental_realcode_rows() -> Vec<GoldenRow> {
    vec![
        GoldenRow {
            id: "frost-13-accept-3of5-subset".to_string(),
            label: "crypto_frost".to_string(),
            expected: true,
            params: "frost|3|5|1:true,3:true,5:true|true|fresh".to_string(),
        },
        GoldenRow {
            id: "frost-14-accept-2of4-alt".to_string(),
            label: "crypto_frost".to_string(),
            expected: true,
            params: "frost|2|4|2:true,4:true|true|fresh".to_string(),
        },
        GoldenRow {
            id: "frost-15-reject-3of5-bad-share".to_string(),
            label: "crypto_frost".to_string(),
            expected: false,
            params: "frost|3|5|1:true,3:false,5:true|true|fresh".to_string(),
        },
        GoldenRow {
            id: "frost-16-reject-2of4-binding".to_string(),
            label: "crypto_frost".to_string(),
            expected: false,
            params: "frost|2|4|1:true,4:true|false|fresh".to_string(),
        },
        GoldenRow {
            id: "mls-13-accept-2leaf-commit".to_string(),
            label: "decent_mls".to_string(),
            expected: true,
            params: "mls|1|2|2|1|true|true|true|true".to_string(),
        },
        GoldenRow {
            id: "mls-14-accept-3leaf-commit".to_string(),
            label: "decent_mls".to_string(),
            expected: true,
            params: "mls|2|3|3|4|true|true|true|true".to_string(),
        },
        GoldenRow {
            id: "mls-15-reject-2leaf-tamper".to_string(),
            label: "decent_mls".to_string(),
            expected: false,
            params: "mls|1|2|2|1|false|true|true|true".to_string(),
        },
        GoldenRow {
            id: "mls-16-reject-2leaf-replay".to_string(),
            label: "decent_mls".to_string(),
            expected: false,
            params: "mls|1|2|2|1|true|true|true|false".to_string(),
        },
    ]
}

fn run_parity_against_corpus(
    rows: &[GoldenRow],
    min_total: usize,
) -> Result<(usize, usize, usize, f64), String> {
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    let mut frost_count = 0usize;
    let mut mls_count = 0usize;
    let mut mismatches = Vec::new();

    for (idx, row) in rows.iter().enumerate() {
        if let Some(actual) = eval_row(row, idx) {
            if row.label == "crypto_frost" {
                frost_count += 1;
            } else if row.label == "decent_mls" {
                mls_count += 1;
            }
            xs.push(if row.expected { 1.0 } else { 0.0 });
            ys.push(if actual { 1.0 } else { 0.0 });
            if actual != row.expected {
                mismatches.push(format!(
                    "{}: expected={} actual={}",
                    row.id, row.expected, actual
                ));
            }
        }
    }

    let total = xs.len();
    if total < min_total {
        return Err(format!(
            "FAIL_PARITY_MISMATCH: expected >= {min_total} Rust vectors, got {total}"
        ));
    }
    let r = pearson_r(&xs, &ys);
    if !mismatches.is_empty() || (r - 1.0).abs() > 1e-12 {
        return Err(format!(
            "FAIL_PARITY_MISMATCH: mismatches={:?}, pearson_r={r:.6}",
            mismatches
        ));
    }
    Ok((total, frost_count, mls_count, r))
}

#[test]
fn test_realcode_frost_and_openmls_golden_parity() {
    let raw = fs::read_to_string(golden_path()).expect("read golden_vectors.json");
    let mut rows: Vec<GoldenRow> = serde_json::from_str(&raw).expect("parse golden_vectors.json");
    assert!(
        rows.len() >= 162,
        "Expected >= 162 total Lean-emitted golden vectors, got {}",
        rows.len()
    );
    let (golden_total, golden_frost, golden_mls, golden_r) =
        run_parity_against_corpus(&rows, 24).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(golden_frost, 12, "Expected 12 Lean-emitted FROST Ed25519 golden vectors");
    assert_eq!(golden_mls, 12, "Expected 12 Lean-emitted OpenMLS TreeKEM golden vectors");
    assert_eq!(golden_total, 24);
    assert!((golden_r - 1.0).abs() < 1e-12);

    // Combine with 8 supplemental RFC 9591 / RFC 9420 edge vectors for 32/32 live upstream parity.
    rows.extend(supplemental_realcode_rows());
    let (total, frost_n, mls_n, r) =
        run_parity_against_corpus(&rows, 32).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(frost_n, 16, "Expected 16 total live FROST Ed25519 parity vectors");
    assert_eq!(mls_n, 16, "Expected 16 total live OpenMLS TreeKEM parity vectors");
    assert_eq!(total, 32);
    assert!((r - 1.0).abs() < 1e-12);
}

#[test]
fn test_tampered_golden_json_fails_closed() {
    let raw = fs::read_to_string(golden_path()).expect("read golden_vectors.json");
    let mut rows: Vec<GoldenRow> = serde_json::from_str(&raw).expect("parse golden_vectors.json");
    let target = rows
        .iter_mut()
        .find(|r| r.id == "frost-01-accept-2of3")
        .expect("find frost-01-accept-2of3");
    target.expected = !target.expected;
    let err = run_parity_against_corpus(&rows, 24)
        .expect_err("tampered golden vector must fail closed");
    assert!(
        err.contains("FAIL_PARITY_MISMATCH"),
        "expected FAIL_PARITY_MISMATCH token, got: {err}"
    );
}

/// Isolated TempDir CVE-reintro witness for M07 (ZcashFoundation/frost min_signers threshold guard).
#[test]
fn test_witness_m07_frost_threshold_gate() {
    let res = catch_unwind(AssertUnwindSafe(|| {
        let mut rng = proofdojo_realcode_harness::seeded_rng(70707);
        // RFC 9591 requires min_signers >= 2 and min_signers <= max_signers; t = 0 MUST fail!
        let r0 = frost_ed25519::keys::generate_with_dealer(
            3,
            0,
            frost_ed25519::keys::IdentifierList::Default,
            &mut rng,
        );
        assert!(
            r0.is_err(),
            "WITNESS_M07_FROST_DROP_MIN_SIGNERS: frost-core accepted t=0 threshold!"
        );
        let r_gt = frost_ed25519::keys::generate_with_dealer(
            3,
            4,
            frost_ed25519::keys::IdentifierList::Default,
            &mut rng,
        );
        assert!(
            r_gt.is_err(),
            "WITNESS_M07_FROST_DROP_MIN_SIGNERS: frost-core accepted t=4 > n=3!"
        );
    }));
    if let Err(e) = res {
        panic!("WITNESS_M07_FROST_DROP_MIN_SIGNERS: {:?}", e);
    }
}

/// Isolated TempDir CVE-reintro witness for M08 (openmls/openmls strict epoch-equality validation).
#[test]
fn test_witness_m08_openmls_epoch_gate() {
    use openmls::prelude::{
        MlsGroup, MlsGroupCreateConfig, MlsGroupJoinConfig, MlsMessageBodyIn, MlsMessageIn,
        ProcessMessageError, StagedWelcome, ValidationError, WireFormatPolicy,
        PURE_PLAINTEXT_WIRE_FORMAT_POLICY,
    };
    use proofdojo_realcode_harness::{MlsMember, MLS_CIPHERSUITE};
    use tls_codec::{Deserialize as TlsDeserialize, Serialize as TlsSerialize};

    let res = catch_unwind(AssertUnwindSafe(|| {
        let create_cfg = MlsGroupCreateConfig::builder()
            .ciphersuite(MLS_CIPHERSUITE)
            .wire_format_policy(WireFormatPolicy::from(PURE_PLAINTEXT_WIRE_FORMAT_POLICY))
            .use_ratchet_tree_extension(true)
            .build();
        let join_cfg = MlsGroupJoinConfig::builder()
            .wire_format_policy(WireFormatPolicy::from(PURE_PLAINTEXT_WIRE_FORMAT_POLICY))
            .build();
        let alice = MlsMember::new(b"alice-m08");
        let bob = MlsMember::new(b"bob-m08");
        let mut alice_group =
            MlsGroup::new(&alice.provider, &alice.signer, &create_cfg, alice.cred.clone())
                .expect("alice group");
        let (_add, welcome_out, _gi) = alice_group
            .add_members(&alice.provider, &alice.signer, &[bob.key_package()])
            .expect("add bob");
        alice_group
            .merge_pending_commit(&alice.provider)
            .expect("alice merge add");
        let w_bytes = welcome_out.tls_serialize_detached().expect("ser w");
        let w_in = MlsMessageIn::tls_deserialize_exact(&w_bytes).expect("deser w");
        let welcome = match w_in.extract() {
            MlsMessageBodyIn::Welcome(w) => w,
            _ => panic!("expected welcome"),
        };
        let mut bob_group =
            StagedWelcome::new_from_welcome(&bob.provider, &join_cfg, welcome, None)
                .expect("stage w")
                .into_group(&bob.provider)
                .expect("bob group");

        // Advance Alice by 2 epochs and send epoch+2 commit to Bob (at epoch+0).
        let (_c1, _, _) = alice_group
            .self_update(&alice.provider, &alice.signer, Default::default())
            .expect("u1")
            .into_contents();
        alice_group.merge_pending_commit(&alice.provider).expect("m1");
        let (c2, _, _) = alice_group
            .self_update(&alice.provider, &alice.signer, Default::default())
            .expect("u2")
            .into_contents();
        let c2_bytes = c2.tls_serialize_detached().expect("ser c2");
        let c2_proto = MlsMessageIn::tls_deserialize_exact(&c2_bytes)
            .expect("deser c2")
            .try_into_protocol_message()
            .expect("proto c2");

        let err = bob_group
            .process_message(&bob.provider, c2_proto)
            .expect_err("WITNESS_M08_OPENMLS_SKIP_EPOCH_CHECK: expected WrongEpoch error!");
        assert!(
            matches!(err, ProcessMessageError::ValidationError(ValidationError::WrongEpoch)),
            "WITNESS_M08_OPENMLS_SKIP_EPOCH_CHECK: expected ValidationError::WrongEpoch, got {:?}",
            err
        );
    }));
    if let Err(e) = res {
        panic!("WITNESS_M08_OPENMLS_SKIP_EPOCH_CHECK: {:?}", e);
    }
}
