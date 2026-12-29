//! Offline Portable Cryptographic Mastery Receipt JSON generator & verifier.
//!
//! Computes deterministic domain-separated SHA-256 (`0x03` mastery cert tag from Pillar 53
//! `pcekDomainTagOf 3 = 0x03`) + RFC 6962 `0x00` Merkle leaf commitment over:
//!   `(learner_id, completed_labs_mask, counterexample_witness_hash,
//!     fsrs_stability_bps, wasm_sha256_prefix, k8_traps_caught)`
//!
//! Bit-exact with `python -m proofdojo.cli verify-receipt` and browser `.wasm`.
//! Zero external crates, `#![forbid(unsafe_code)]`.

use crate::sha256::{bytes_to_hex, Sha256};
use crate::tlog::hash_leaf;

/// Schema version for portable ProofDojo cryptographic mastery receipts.
pub const MASTERY_RECEIPT_SCHEMA: &str = "proofdojo_mastery_receipt.v1";

/// Single-byte mastery certificate domain tag matching Lean `pcekDomainTagOf 3 = 0x03`.
pub const MASTERY_DOMAIN_TAG: u8 = 0x03;

/// ASCII domain separator immediately following `MASTERY_DOMAIN_TAG`.
pub const MASTERY_DOMAIN_PREFIX: &[u8] = b"PCEK_MASTERY_V1\0";

/// Maximum 14-lab completion bitmask (`(1 << 14) - 1 = 0x3FFF = 16383`).
pub const MAX_LABS_MASK: u32 = 0x3FFF;

/// Maximum 3-trap Kernel `#8` bitmask (`0b111 = 7` for `v01|v02|v03`).
pub const MAX_K8_TRAPS_MASK: u32 = 7;

/// Inputs committing a learner's offline mastery proof receipt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MasteryReceiptInput {
    pub learner_id: String,
    pub completed_labs_mask: u32,
    pub counterexample_witness_hash: u32,
    pub fsrs_stability_bps: u32,
    pub wasm_sha256_prefix: String,
    pub k8_traps_caught: u32,
}

/// Complete portable cryptographic mastery receipt with `0x03` SHA-256 digest and RFC 6962 leaf.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MasteryReceipt {
    pub schema: String,
    pub learner_id: String,
    pub completed_labs_mask: u32,
    pub counterexample_witness_hash: u32,
    pub fsrs_stability_bps: u32,
    pub wasm_sha256_prefix: String,
    pub k8_traps_caught: u32,
    pub domain_tag_hex: String,
    pub receipt_sha256: String,
    pub merkle_leaf_sha256: String,
}

fn is_valid_learner_id(s: &str) -> bool {
    let b = s.as_bytes();
    if b.is_empty() || b.len() > 64 {
        return false;
    }
    b.iter()
        .all(|&c| (0x21..=0x7E).contains(&c) && c != b'|' && c != b'"' && c != b'\\')
}

fn is_valid_hex_lower(s: &str, expected_len: usize) -> bool {
    s.len() == expected_len
        && s.bytes()
            .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
}

/// Validate input domain bounds before generating or verifying a mastery receipt.
pub fn validate_mastery_input(inp: &MasteryReceiptInput) -> bool {
    is_valid_learner_id(&inp.learner_id)
        && inp.completed_labs_mask > 0
        && inp.completed_labs_mask <= MAX_LABS_MASK
        && inp.counterexample_witness_hash > 0
        && (100..=365_000).contains(&inp.fsrs_stability_bps)
        && is_valid_hex_lower(&inp.wasm_sha256_prefix, 16)
        && inp.k8_traps_caught <= MAX_K8_TRAPS_MASK
}

/// Canonical pipe-delimited payload hashed under domain tag `0x03`.
pub fn canonical_mastery_payload(inp: &MasteryReceiptInput) -> String {
    format!(
        "proofdojo_mastery_v1|{}|{}|{}|{}|{}|{}",
        inp.learner_id,
        inp.completed_labs_mask,
        inp.counterexample_witness_hash,
        inp.fsrs_stability_bps,
        inp.wasm_sha256_prefix,
        inp.k8_traps_caught
    )
}

/// Compute `([0x03] || "PCEK_MASTERY_V1\0" || payload)` SHA-256 and RFC 6962 `0x00` Merkle leaf.
pub fn compute_mastery_commitments(inp: &MasteryReceiptInput) -> ([u8; 32], [u8; 32]) {
    let payload = canonical_mastery_payload(inp);
    let mut h = Sha256::new();
    h.update(&[MASTERY_DOMAIN_TAG]);
    h.update(MASTERY_DOMAIN_PREFIX);
    h.update(payload.as_bytes());
    let receipt_digest = h.finalize();
    let merkle_leaf = hash_leaf(&receipt_digest);
    (receipt_digest, merkle_leaf)
}

/// Generate a complete portable mastery receipt, returning `None` if any input fails bounds checks.
pub fn generate_mastery_receipt(inp: &MasteryReceiptInput) -> Option<MasteryReceipt> {
    if !validate_mastery_input(inp) {
        return None;
    }
    let (receipt_digest, merkle_leaf) = compute_mastery_commitments(inp);
    Some(MasteryReceipt {
        schema: MASTERY_RECEIPT_SCHEMA.to_string(),
        learner_id: inp.learner_id.clone(),
        completed_labs_mask: inp.completed_labs_mask,
        counterexample_witness_hash: inp.counterexample_witness_hash,
        fsrs_stability_bps: inp.fsrs_stability_bps,
        wasm_sha256_prefix: inp.wasm_sha256_prefix.clone(),
        k8_traps_caught: inp.k8_traps_caught,
        domain_tag_hex: "0x03".to_string(),
        receipt_sha256: bytes_to_hex(&receipt_digest),
        merkle_leaf_sha256: bytes_to_hex(&merkle_leaf),
    })
}

impl MasteryReceipt {
    /// Format deterministic compact JSON matching browser `.wasm` and Python CLI.
    pub fn to_json(&self) -> String {
        format!(
            "{{\"schema\":\"{}\",\"learner_id\":\"{}\",\"completed_labs_mask\":{},\"counterexample_witness_hash\":{},\"fsrs_stability_bps\":{},\"wasm_sha256_prefix\":\"{}\",\"k8_traps_caught\":{},\"domain_tag_hex\":\"{}\",\"receipt_sha256\":\"{}\",\"merkle_leaf_sha256\":\"{}\"}}",
            self.schema,
            self.learner_id,
            self.completed_labs_mask,
            self.counterexample_witness_hash,
            self.fsrs_stability_bps,
            self.wasm_sha256_prefix,
            self.k8_traps_caught,
            self.domain_tag_hex,
            self.receipt_sha256,
            self.merkle_leaf_sha256
        )
    }
}

/// Verify a `MasteryReceipt` struct against all domain bounds, `0x03` SHA-256, and RFC 6962 leaf.
pub fn verify_mastery_receipt(receipt: &MasteryReceipt) -> bool {
    if receipt.schema != MASTERY_RECEIPT_SCHEMA || receipt.domain_tag_hex != "0x03" {
        return false;
    }
    if !is_valid_hex_lower(&receipt.receipt_sha256, 64)
        || !is_valid_hex_lower(&receipt.merkle_leaf_sha256, 64)
    {
        return false;
    }
    let inp = MasteryReceiptInput {
        learner_id: receipt.learner_id.clone(),
        completed_labs_mask: receipt.completed_labs_mask,
        counterexample_witness_hash: receipt.counterexample_witness_hash,
        fsrs_stability_bps: receipt.fsrs_stability_bps,
        wasm_sha256_prefix: receipt.wasm_sha256_prefix.clone(),
        k8_traps_caught: receipt.k8_traps_caught,
    };
    if !validate_mastery_input(&inp) {
        return false;
    }
    let (exp_rcpt, exp_leaf) = compute_mastery_commitments(&inp);
    receipt.receipt_sha256 == bytes_to_hex(&exp_rcpt)
        && receipt.merkle_leaf_sha256 == bytes_to_hex(&exp_leaf)
}

/* ==================== Minimal Zero-Dep Whitespace-Tolerant Flat JSON Parser ==================== */

enum JsonAtom {
    Str(String),
    U32(u32),
}

fn skip_ws(b: &[u8], i: &mut usize) {
    while *i < b.len() && matches!(b[*i], b' ' | b'\n' | b'\r' | b'\t') {
        *i += 1;
    }
}

fn parse_json_string(b: &[u8], i: &mut usize) -> Option<String> {
    if *i >= b.len() || b[*i] != b'"' {
        return None;
    }
    *i += 1;
    let start = *i;
    while *i < b.len() && b[*i] != b'"' {
        if b[*i] == b'\\' || b[*i] < 0x20 {
            return None;
        }
        *i += 1;
    }
    if *i >= b.len() {
        return None;
    }
    let s = core::str::from_utf8(&b[start..*i]).ok()?.to_string();
    *i += 1;
    Some(s)
}

fn parse_json_u32(b: &[u8], i: &mut usize) -> Option<u32> {
    let start = *i;
    while *i < b.len() && b[*i].is_ascii_digit() {
        *i += 1;
    }
    if *i == start {
        return None;
    }
    let s = core::str::from_utf8(&b[start..*i]).ok()?;
    s.parse::<u32>().ok()
}

/// Parse a flat JSON object representing a `MasteryReceipt` (whitespace-tolerant, zero external crates).
pub fn parse_mastery_receipt_json(json: &str) -> Option<MasteryReceipt> {
    let b = json.as_bytes();
    let mut i = 0usize;
    skip_ws(b, &mut i);
    if i >= b.len() || b[i] != b'{' {
        return None;
    }
    i += 1;

    let mut schema: Option<String> = None;
    let mut learner_id: Option<String> = None;
    let mut completed_labs_mask: Option<u32> = None;
    let mut counterexample_witness_hash: Option<u32> = None;
    let mut fsrs_stability_bps: Option<u32> = None;
    let mut wasm_sha256_prefix: Option<String> = None;
    let mut k8_traps_caught: Option<u32> = None;
    let mut domain_tag_hex: Option<String> = None;
    let mut receipt_sha256: Option<String> = None;
    let mut merkle_leaf_sha256: Option<String> = None;

    skip_ws(b, &mut i);
    if i < b.len() && b[i] == b'}' {
        return None;
    }

    loop {
        skip_ws(b, &mut i);
        let key = parse_json_string(b, &mut i)?;
        skip_ws(b, &mut i);
        if i >= b.len() || b[i] != b':' {
            return None;
        }
        i += 1;
        skip_ws(b, &mut i);
        if i >= b.len() {
            return None;
        }
        let val = if b[i] == b'"' {
            JsonAtom::Str(parse_json_string(b, &mut i)?)
        } else {
            JsonAtom::U32(parse_json_u32(b, &mut i)?)
        };

        match (key.as_str(), val) {
            ("schema", JsonAtom::Str(s)) if schema.is_none() => schema = Some(s),
            ("learner_id", JsonAtom::Str(s)) if learner_id.is_none() => learner_id = Some(s),
            ("completed_labs_mask", JsonAtom::U32(v)) if completed_labs_mask.is_none() => {
                completed_labs_mask = Some(v)
            }
            ("counterexample_witness_hash", JsonAtom::U32(v))
                if counterexample_witness_hash.is_none() =>
            {
                counterexample_witness_hash = Some(v)
            }
            ("fsrs_stability_bps", JsonAtom::U32(v)) if fsrs_stability_bps.is_none() => {
                fsrs_stability_bps = Some(v)
            }
            ("wasm_sha256_prefix", JsonAtom::Str(s)) if wasm_sha256_prefix.is_none() => {
                wasm_sha256_prefix = Some(s)
            }
            ("k8_traps_caught", JsonAtom::U32(v)) if k8_traps_caught.is_none() => {
                k8_traps_caught = Some(v)
            }
            ("domain_tag_hex", JsonAtom::Str(s)) if domain_tag_hex.is_none() => {
                domain_tag_hex = Some(s)
            }
            ("receipt_sha256", JsonAtom::Str(s)) if receipt_sha256.is_none() => {
                receipt_sha256 = Some(s)
            }
            ("merkle_leaf_sha256", JsonAtom::Str(s)) if merkle_leaf_sha256.is_none() => {
                merkle_leaf_sha256 = Some(s)
            }
            _ => return None,
        }

        skip_ws(b, &mut i);
        if i >= b.len() {
            return None;
        }
        if b[i] == b',' {
            i += 1;
            continue;
        }
        if b[i] == b'}' {
            i += 1;
            break;
        }
        return None;
    }

    skip_ws(b, &mut i);
    if i != b.len() {
        return None;
    }

    Some(MasteryReceipt {
        schema: schema?,
        learner_id: learner_id?,
        completed_labs_mask: completed_labs_mask?,
        counterexample_witness_hash: counterexample_witness_hash?,
        fsrs_stability_bps: fsrs_stability_bps?,
        wasm_sha256_prefix: wasm_sha256_prefix?,
        k8_traps_caught: k8_traps_caught?,
        domain_tag_hex: domain_tag_hex?,
        receipt_sha256: receipt_sha256?,
        merkle_leaf_sha256: merkle_leaf_sha256?,
    })
}

/// Parse and verify a serialized Mastery Receipt JSON string.
pub fn verify_mastery_receipt_json(json: &str) -> bool {
    match parse_mastery_receipt_json(json) {
        Some(r) => verify_mastery_receipt(&r),
        None => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mastery_receipt_roundtrip_and_tamper_rejection() {
        let inp = MasteryReceiptInput {
            learner_id: "learner-demo".to_string(),
            completed_labs_mask: 0x3FFF,
            counterexample_witness_hash: 104_729,
            fsrs_stability_bps: 1849,
            wasm_sha256_prefix: "0123456789abcdef".to_string(),
            k8_traps_caught: 7,
        };
        let rcpt = generate_mastery_receipt(&inp).expect("valid receipt");
        let json = rcpt.to_json();
        assert!(verify_mastery_receipt(&rcpt));
        assert!(verify_mastery_receipt_json(&json));

        // Pretty-printed JSON must also verify
        let pretty = format!(
            "{{\n  \"schema\": \"{}\",\n  \"learner_id\": \"{}\",\n  \"completed_labs_mask\": {},\n  \"counterexample_witness_hash\": {},\n  \"fsrs_stability_bps\": {},\n  \"wasm_sha256_prefix\": \"{}\",\n  \"k8_traps_caught\": {},\n  \"domain_tag_hex\": \"0x03\",\n  \"receipt_sha256\": \"{}\",\n  \"merkle_leaf_sha256\": \"{}\"\n}}",
            rcpt.schema,
            rcpt.learner_id,
            rcpt.completed_labs_mask,
            rcpt.counterexample_witness_hash,
            rcpt.fsrs_stability_bps,
            rcpt.wasm_sha256_prefix,
            rcpt.k8_traps_caught,
            rcpt.receipt_sha256,
            rcpt.merkle_leaf_sha256
        );
        assert!(verify_mastery_receipt_json(&pretty));

        // Tampering any field must fail closed
        let tampered_stab = json.replace("1849", "1850");
        assert!(!verify_mastery_receipt_json(&tampered_stab));
        let tampered_k8 = json.replace("\"k8_traps_caught\":7", "\"k8_traps_caught\":6");
        assert!(!verify_mastery_receipt_json(&tampered_k8));
        let mut tampered_leaf = rcpt.clone();
        tampered_leaf.merkle_leaf_sha256 = "0".repeat(64);
        assert!(!verify_mastery_receipt(&tampered_leaf));
    }
}
