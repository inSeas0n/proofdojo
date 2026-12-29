#![forbid(unsafe_code)]

//! Native CLI binary for `pcek_core`: `selftest` and `parity-check`.
//! Zero external crates, `#![forbid(unsafe_code)]`.

use std::env;
use std::io::{self, Read};
use std::process::ExitCode;

use pcek_core::ed25519::{
    add_order_l_to_sig_s, domain_signing_bytes, ed25519_sign_from_seed, ed25519_verify,
    ed25519_verify_domain,
};
use pcek_core::mastery::{
    generate_mastery_receipt, verify_mastery_receipt_json, MasteryReceiptInput,
};
use pcek_core::pcek::{
    canonical_parity_scenarios, crypto_receipt_admit, effective_cap_mask,
    fsrs_lapse_stability_bps, fsrs_next_stability_bps, learning_mastery_admit, os_sandbox_admit,
    os_triple_jail_admit, oss_palomar7_admit, oss_palomar8_admit, pcek_bundle_admit,
    pcek_teaching_credit, tlog_quorum_admit,
};
use pcek_core::refuto_k8::{eval_refuto_k8, RefutoK8Case, RefutoK8Verdict};
use pcek_core::sha256::{hex_to_bytes, pcek_domain_hash_hex, sha256_hex};
use pcek_core::tlog::{
    compute_merkle_root, format_c2sp_checkpoint, generate_consistency_proof,
    generate_inclusion_proof, verify_c2sp_quorum, verify_consistency_proof,
    verify_inclusion_proof, WitnessCosig, WitnessKey,
};
use pcek_core::vm::{exec_canonical, VmError, VmOk};

fn run_selftest() -> bool {
    // 1. NIST FIPS 180-4 SHA-256 vectors + PCEK domain separation
    let sha_empty = sha256_hex(b"")
        == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
    let sha_abc = sha256_hex(b"abc")
        == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    let sha_448 = sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
        == "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1";
    let domain_ok = pcek_domain_hash_hex(b"abc") == sha256_hex(b"PCEK_V1\0abc")
        && pcek_domain_hash_hex(b"abc") != sha256_hex(b"abc");
    let sha256_ok = sha_empty && sha_abc && sha_448 && domain_ok;

    // 2. Official RFC 8032 Section 7.1 TV1, TV2, TV3 + 6 negative controls
    let tv1_pk = hex_to_bytes("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
        .unwrap();
    let tv1_sig = hex_to_bytes("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b")
        .unwrap();
    let tv2_pk = hex_to_bytes("3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c")
        .unwrap();
    let tv2_sig = hex_to_bytes("92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00")
        .unwrap();
    let tv3_pk = hex_to_bytes("fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025")
        .unwrap();
    let tv3_sig = hex_to_bytes("6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a")
        .unwrap();

    let tv1_ok = ed25519_verify(&tv1_pk, b"", &tv1_sig).verified;
    let tv2_ok = ed25519_verify(&tv2_pk, &[0x72], &tv2_sig).verified;
    let tv3_ok = ed25519_verify(&tv3_pk, &[0xaf, 0x82], &tv3_sig).verified;

    let mut flip_sig = tv3_sig.clone();
    flip_sig[0] ^= 0x01;
    let neg_flip_sig = !ed25519_verify(&tv3_pk, &[0xaf, 0x82], &flip_sig).verified;
    let neg_flip_msg = !ed25519_verify(&tv3_pk, &[0x2f, 0x82], &tv3_sig).verified;
    let tv3_arr: [u8; 64] = tv3_sig.clone().try_into().unwrap();
    let malleable = add_order_l_to_sig_s(&tv3_arr);
    let mal_v = ed25519_verify(&tv3_pk, &[0xaf, 0x82], &malleable);
    let neg_malleable = !mal_v.s_canonical && !mal_v.verified;
    let neg_trunc = !ed25519_verify(&tv3_pk, &[0xaf, 0x82], &tv3_sig[..63]).verified;

    let seed: [u8; 32] =
        hex_to_bytes("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
            .unwrap()
            .try_into()
            .unwrap();
    let dom_msg = domain_signing_bytes(b"PCEK_V1", b"receipt");
    let (dom_pk, dom_sig) = ed25519_sign_from_seed(&seed, &dom_msg);
    let neg_wrong_domain = ed25519_verify_domain(&dom_pk, b"PCEK_V1", b"receipt", &dom_sig)
        .verified
        && !ed25519_verify_domain(&dom_pk, b"WRONG_DOM", b"receipt", &dom_sig).verified;

    let torsion_pk =
        hex_to_bytes("c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a").unwrap();
    let tor_v = ed25519_verify(&torsion_pk, &[0xaf, 0x82], &tv3_sig);
    let neg_torsion = tor_v.point_on_curve && !tor_v.cofactor_clear && !tor_v.verified;

    let ed25519_ok = tv1_ok
        && tv2_ok
        && tv3_ok
        && neg_flip_sig
        && neg_flip_msg
        && neg_malleable
        && neg_trunc
        && neg_wrong_domain
        && neg_torsion;

    // 3. C2SP Transparency Log inclusion + consistency + 3f+1 quorum
    let entries: Vec<Vec<u8>> = (0..7).map(|i| format!("leaf-{i}").into_bytes()).collect();
    let leaves: Vec<&[u8]> = entries.iter().map(|v| v.as_slice()).collect();
    let root3 = compute_merkle_root(&leaves[..3]);
    let root7 = compute_merkle_root(&leaves);
    let incl = generate_inclusion_proof(&leaves, 5).unwrap();
    let cons = generate_consistency_proof(&leaves, 3).unwrap();
    let incl_ok = verify_inclusion_proof(leaves[5], 5, 7, &incl, &root7);
    let cons_ok = verify_consistency_proof(3, 7, &root3, &root7, &cons);
    let cp = format_c2sp_checkpoint("proofdojo.org/tlog/v1", 7, &root7);
    let w_seeds: [[u8; 32]; 4] = [[0x11; 32], [0x22; 32], [0x33; 32], [0x44; 32]];
    let mut roster = Vec::new();
    let mut cosigs = Vec::new();
    for (idx, s) in w_seeds.iter().enumerate() {
        let (pk, sig) = ed25519_sign_from_seed(s, cp.as_bytes());
        roster.push(WitnessKey {
            id: (idx + 1) as u32,
            pubkey: pk,
        });
        cosigs.push(WitnessCosig {
            witness_id: (idx + 1) as u32,
            signature: sig,
        });
    }
    let quorum_accept = verify_c2sp_quorum(
        &cp,
        3,
        &root3,
        &cons,
        leaves[5],
        5,
        &incl,
        &roster,
        1,
        &cosigs[0..3],
    )
    .admitted;
    let quorum_reject_dup = !verify_c2sp_quorum(
        &cp,
        3,
        &root3,
        &cons,
        leaves[5],
        5,
        &incl,
        &roster,
        1,
        &[cosigs[0], cosigs[0], cosigs[1]],
    )
    .admitted;
    let tlog_ok = incl_ok && cons_ok && quorum_accept && quorum_reject_dup;

    // 4. Pillar 53 6-gate checks
    let os_ok = effective_cap_mask(0x0F, 0x07) == 0x07
        && os_sandbox_admit(0x0F, 0x0F, 0x07, 0x05, true, true, true, true)
        && !os_sandbox_admit(0x07, 0x0F, 0x07, 0x05, true, true, true, true);
    let fsrs_ok = fsrs_next_stability_bps(1000, 8500, 20_000) == 1301
        && fsrs_lapse_stability_bps(1000, 3000) == 300
        && learning_mastery_admit(0x07, 0x07, 0x08, 1000, 1301, 8500, 20_000, true);
    let teach_ok =
        pcek_teaching_credit(true, 0x51A7, 1, 2, false, 1, 2, 7200, 5000, 8500, 15, 20) == 15
            && pcek_teaching_credit(false, 0x51A7, 1, 2, false, 1, 2, 7200, 5000, 8500, 15, 20)
                == 0;
    let scenarios = canonical_parity_scenarios();
    let bundle_ok = scenarios
        .iter()
        .all(|s| pcek_bundle_admit(&s.bundle) == s.expected);

    // 5. 8-opcode fuel-bounded VM + OS Triple-Jail + Palomar 8/8 + Refuto K8 + Mastery Receipt
    let vm_prog1_ok = exec_canonical(1, 32) == Ok(VmOk { val: 42, steps: 10 });
    let vm_prog2_ok = exec_canonical(2, 32) == Ok(VmOk { val: 184, steps: 8 });
    let vm_zero_fuel_ok = exec_canonical(1, 0) == Err(VmError::OutOfFuel);
    let vm_low_fuel_ok = exec_canonical(2, 3) == Err(VmError::OutOfFuel);
    let vm_ok = vm_prog1_ok && vm_prog2_ok && vm_zero_fuel_ok && vm_low_fuel_ok;

    let triple_jail_ok = os_triple_jail_admit(15, 7, 5, 5, true, true, true, true, true, true)
        && !os_triple_jail_admit(15, 7, 5, 5, true, true, true, true, false, true)
        && !os_triple_jail_admit(15, 7, 5, 5, true, true, true, true, true, false);
    let palomar8_ok = oss_palomar8_admit(5, 0, 0, 0, 340, 20, 20, 0, 0)
        && !oss_palomar8_admit(5, 0, 0, 0, 340, 20, 20, 0, 1);

    let k8_ok = eval_refuto_k8(RefutoK8Case::V01TrivTruePos).verdict
        == RefutoK8Verdict::RefutedTrivTruePos
        && eval_refuto_k8(RefutoK8Case::V02TrivFalseNeg).verdict
            == RefutoK8Verdict::RefutedTrivFalseNeg
        && eval_refuto_k8(RefutoK8Case::V03PadoaUnderconstrained).verdict
            == RefutoK8Verdict::RefutedPadoaUnderconstrained
        && eval_refuto_k8(RefutoK8Case::CleanNonVacuous).verdict
            == RefutoK8Verdict::PassRefutoClean;

    let mastery_inp = MasteryReceiptInput {
        learner_id: "learner-selftest".to_string(),
        completed_labs_mask: 0x3FFF,
        counterexample_witness_hash: 104_729,
        fsrs_stability_bps: 1849,
        wasm_sha256_prefix: "0123456789abcdef".to_string(),
        k8_traps_caught: 7,
    };
    let mastery_ok = match generate_mastery_receipt(&mastery_inp) {
        Some(r) => {
            let j = r.to_json();
            let tampered = j.replace("1849", "1850");
            verify_mastery_receipt_json(&j) && !verify_mastery_receipt_json(&tampered)
        }
        None => false,
    };

    let all_passed = sha256_ok
        && ed25519_ok
        && tlog_ok
        && os_ok
        && fsrs_ok
        && teach_ok
        && bundle_ok
        && vm_ok
        && triple_jail_ok
        && palomar8_ok
        && k8_ok
        && mastery_ok;

    println!(
        "{{\"tool\":\"pcek_cli\",\"command\":\"selftest\",\"zero_external_crates\":true,\"forbid_unsafe\":true,\"sha256_fips180_4\":{sha256_ok},\"ed25519_rfc8032_tv1\":{tv1_ok},\"ed25519_rfc8032_tv2\":{tv2_ok},\"ed25519_rfc8032_tv3\":{tv3_ok},\"ed25519_neg_controls\":{},\"tlog_c2sp_quorum\":{tlog_ok},\"os_sandbox_gate\":{os_ok},\"fsrs_learning_gate\":{fsrs_ok},\"teaching_credit_gate\":{teach_ok},\"bundle_16_scenarios\":{bundle_ok},\"vm_8opcode\":{vm_ok},\"os_triple_jail\":{triple_jail_ok},\"oss_palomar8\":{palomar8_ok},\"refuto_k8\":{k8_ok},\"mastery_receipt\":{mastery_ok},\"passed\":{all_passed}}}",
        neg_flip_sig && neg_flip_msg && neg_malleable && neg_trunc && neg_wrong_domain && neg_torsion
    );
    all_passed
}

/// Evaluate pipe-delimited Pillar 53 parity lines when `--stdin` is passed, or run canonical scenarios.
fn eval_pipe_case(line: &str) -> Option<(String, bool)> {
    let trimmed = line.trim();
    if trimmed.is_empty() {
        return None;
    }
    let parts: Vec<&str> = trimmed.split('|').collect();
    let parse_u32 = |i: usize| -> Option<u32> { parts.get(i)?.parse::<u32>().ok() };
    let parse_bool = |i: usize| -> Option<bool> {
        match *parts.get(i)? {
            "true" | "1" => Some(true),
            "false" | "0" => Some(false),
            _ => None,
        }
    };
    match *parts.first()? {
        "os" => {
            let v = os_sandbox_admit(
                parse_u32(1)?,
                parse_u32(2)?,
                parse_u32(3)?,
                parse_u32(4)?,
                parse_bool(5)?,
                parse_bool(6)?,
                parse_bool(7)?,
                parse_bool(8)?,
            );
            Some(("os".to_string(), v))
        }
        "crypto" => {
            let v = crypto_receipt_admit(
                parse_u32(1)?,
                parse_u32(2)?,
                parse_bool(3)?,
                parse_bool(4)?,
                parse_bool(5)?,
                parse_bool(6)?,
                parse_bool(7)?,
                parse_bool(8)?,
            );
            Some(("crypto".to_string(), v))
        }
        "tlog" => {
            let v = tlog_quorum_admit(
                parse_u32(1)?,
                parse_u32(2)?,
                parse_u32(3)?,
                parse_u32(4)?,
                parse_u32(5)?,
                parse_u32(6)?,
                parse_u32(7)?,
                parse_bool(8)?,
                parse_bool(9)?,
                parse_u32(10)?,
                parse_u32(11)?,
                parse_bool(12)?,
            );
            Some(("tlog".to_string(), v))
        }
        "learning" => {
            let v = learning_mastery_admit(
                parse_u32(1)?,
                parse_u32(2)?,
                parse_u32(3)?,
                parse_u32(4)?,
                parse_u32(5)?,
                parse_u32(6)?,
                parse_u32(7)?,
                parse_bool(8)?,
            );
            Some(("learning".to_string(), v))
        }
        "teaching" => {
            let credit = pcek_teaching_credit(
                parse_bool(1)?,
                parse_u32(2)?,
                parse_u32(3)?,
                parse_u32(4)?,
                parse_bool(5)?,
                parse_u32(6)?,
                parse_u32(7)?,
                parse_u32(8)?,
                parse_u32(9)?,
                parse_u32(10)?,
                parse_u32(11)?,
                parse_u32(12)?,
            );
            Some(("teaching".to_string(), credit > 0))
        }
        "oss" => {
            let v = oss_palomar7_admit(
                parse_u32(1)?,
                parse_u32(2)?,
                parse_u32(3)?,
                parse_u32(4)?,
                parse_u32(5)?,
                parse_u32(6)?,
                parse_u32(7)?,
                parse_u32(8)?,
            );
            Some(("oss".to_string(), v))
        }
        "vm" => {
            let prog_id: u32 = match *parts.get(1)? {
                "prog1" => 1,
                "prog2" => 2,
                _ => return None,
            };
            let fuel = parse_u32(2)?;
            let exp_val = parts.get(3)?.parse::<u64>().ok()?;
            let exp_steps = parse_u32(4)?;
            let v = exec_canonical(prog_id, fuel)
                == Ok(VmOk {
                    val: exp_val,
                    steps: exp_steps,
                });
            Some(("vm".to_string(), v))
        }
        "triplejail" => {
            let v = os_triple_jail_admit(
                parse_u32(1)?,
                parse_u32(2)?,
                parse_u32(3)?,
                parse_u32(4)?,
                parse_bool(5)?,
                parse_bool(6)?,
                parse_bool(7)?,
                parse_bool(8)?,
                parse_bool(9)?,
                parse_bool(10)?,
            );
            Some(("triplejail".to_string(), v))
        }
        "palomar8" => {
            let v = oss_palomar8_admit(
                parse_u32(1)?,
                parse_u32(2)?,
                parse_u32(3)?,
                parse_u32(4)?,
                parse_u32(5)?,
                parse_u32(6)?,
                parse_u32(7)?,
                parse_u32(8)?,
                parse_u32(9)?,
            );
            Some(("palomar8".to_string(), v))
        }
        _ => None,
    }
}

fn run_parity_check(read_stdin: bool) -> bool {
    if read_stdin {
        let mut buf = String::new();
        if io::stdin().read_to_string(&mut buf).is_err() {
            return false;
        }
        let mut rows = Vec::new();
        let mut count = 0usize;
        for (idx, raw) in buf.lines().enumerate() {
            let trimmed = raw.trim();
            if trimmed.is_empty() {
                continue;
            }
            if let Some((kind, actual)) = eval_pipe_case(trimmed) {
                count += 1;
                rows.push(format!(
                    "{{\"index\":{idx},\"kind\":\"{kind}\",\"actual\":{actual}}}"
                ));
            } else {
                eprintln!("FAIL: malformed parity input line {idx}: {trimmed}");
                return false;
            }
        }
        println!(
            "{{\"tool\":\"pcek_cli\",\"command\":\"parity-check\",\"mode\":\"stdin\",\"checked\":{count},\"results\":[{}],\"passed\":true}}",
            rows.join(",")
        );
        return true;
    }

    let scenarios = canonical_parity_scenarios();
    let mut matched = 0usize;
    let mut items = Vec::with_capacity(scenarios.len());
    for (idx, s) in scenarios.iter().enumerate() {
        let actual = pcek_bundle_admit(&s.bundle);
        if actual == s.expected {
            matched += 1;
        }
        items.push(format!(
            "{{\"index\":{idx},\"id\":\"{}\",\"pillar\":\"{}\",\"expected\":{},\"actual\":{}}}",
            s.id, s.pillar, s.expected, actual
        ));
    }
    let passed = matched == scenarios.len();
    println!(
        "{{\"tool\":\"pcek_cli\",\"command\":\"parity-check\",\"mode\":\"canonical\",\"checked\":{},\"matched\":{},\"passed\":{},\"scenarios\":[{}]}}",
        scenarios.len(),
        matched,
        passed,
        items.join(",")
    );
    passed
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    match args.get(1).map(|s| s.as_str()) {
        Some("selftest") => {
            if run_selftest() {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Some("parity-check") => {
            let use_stdin = args.iter().any(|a| a == "--stdin");
            if run_parity_check(use_stdin) {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        _ => {
            eprintln!("Usage: pcek_cli <selftest | parity-check [--stdin]>");
            ExitCode::from(2)
        }
    }
}
