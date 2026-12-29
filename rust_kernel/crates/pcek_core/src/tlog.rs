//! RFC 6962 / C2SP Transparency Log Merkle inclusion, consistency, checkpoint parsing,
//! and 3f+1 distinct-witness 2f+1 Ed25519 quorum verification.
//! Zero external crates, `#![forbid(unsafe_code)]` enforced at crate root.

use crate::ed25519::ed25519_verify;
use crate::pcek::tlog_quorum_admit;
use crate::sha256::{hex_to_bytes, sha256, Sha256};

/// RFC 6962 leaf domain separation prefix byte.
pub const LEAF_HASH_PREFIX: u8 = 0x00;
/// RFC 6962 interior node domain separation prefix byte.
pub const NODE_HASH_PREFIX: u8 = 0x01;

/// Compute RFC 6962 leaf hash: `SHA-256(0x00 || data)`.
pub fn hash_leaf(data: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(&[LEAF_HASH_PREFIX]);
    h.update(data);
    h.finalize()
}

/// Compute RFC 6962 interior node hash: `SHA-256(0x01 || left || right)`.
pub fn hash_node(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(&[NODE_HASH_PREFIX]);
    h.update(left);
    h.update(right);
    h.finalize()
}

/// Largest power of two strictly less than `n` (requires `n >= 2`).
fn largest_power_of_two_less_than(n: usize) -> usize {
    debug_assert!(n >= 2);
    let m = n - 1;
    1usize << (usize::BITS - 1 - m.leading_zeros())
}

/// Compute RFC 6962 Merkle Tree Hash `MTH(leaves)`.
pub fn compute_merkle_root(leaves: &[&[u8]]) -> [u8; 32] {
    match leaves.len() {
        0 => sha256(b""),
        1 => hash_leaf(leaves[0]),
        n => {
            let k = largest_power_of_two_less_than(n);
            let left = compute_merkle_root(&leaves[..k]);
            let right = compute_merkle_root(&leaves[k..]);
            hash_node(&left, &right)
        }
    }
}

/// Generate an RFC 6962 inclusion proof for `leaf_index` in `leaves`.
pub fn generate_inclusion_proof(leaves: &[&[u8]], leaf_index: usize) -> Option<Vec<[u8; 32]>> {
    if leaves.is_empty() || leaf_index >= leaves.len() {
        return None;
    }
    let mut proof = Vec::new();
    build_inclusion_path(leaves, leaf_index, &mut proof);
    Some(proof)
}

fn build_inclusion_path(leaves: &[&[u8]], m: usize, out: &mut Vec<[u8; 32]>) {
    let n = leaves.len();
    if n <= 1 {
        return;
    }
    let k = largest_power_of_two_less_than(n);
    if m < k {
        build_inclusion_path(&leaves[..k], m, out);
        out.push(compute_merkle_root(&leaves[k..]));
    } else {
        build_inclusion_path(&leaves[k..], m - k, out);
        out.push(compute_merkle_root(&leaves[..k]));
    }
}

/// Verify an RFC 6962 / RFC 9162 §2.1.3.2 Merkle inclusion proof.
pub fn verify_inclusion_proof(
    leaf_data: &[u8],
    leaf_index: u64,
    tree_size: u64,
    proof_hashes: &[[u8; 32]],
    expected_root: &[u8; 32],
) -> bool {
    if tree_size == 0 || leaf_index >= tree_size {
        return false;
    }
    let mut fn_ = leaf_index;
    let mut sn = tree_size - 1;
    let mut r = hash_leaf(leaf_data);

    for p in proof_hashes {
        if sn == 0 {
            return false;
        }
        if (fn_ & 1) == 1 || fn_ == sn {
            r = hash_node(p, &r);
            if (fn_ & 1) == 0 {
                while fn_ != 0 && (fn_ & 1) == 0 {
                    fn_ >>= 1;
                    sn >>= 1;
                }
            }
        } else {
            r = hash_node(&r, p);
        }
        fn_ >>= 1;
        sn >>= 1;
    }

    sn == 0 && &r == expected_root
}

/// Generate an RFC 6962 §2.1.2 consistency proof between `old_size` and `leaves.len()`.
pub fn generate_consistency_proof(leaves: &[&[u8]], old_size: usize) -> Option<Vec<[u8; 32]>> {
    let new_size = leaves.len();
    if old_size > new_size {
        return None;
    }
    if old_size == 0 || old_size == new_size {
        return Some(Vec::new());
    }
    let mut proof = Vec::new();
    build_subproof(old_size, leaves, true, &mut proof);
    Some(proof)
}

fn build_subproof(m: usize, leaves: &[&[u8]], b: bool, out: &mut Vec<[u8; 32]>) {
    let n = leaves.len();
    if m == n {
        if !b {
            out.push(compute_merkle_root(leaves));
        }
        return;
    }
    let k = largest_power_of_two_less_than(n);
    if m <= k {
        build_subproof(m, &leaves[..k], b, out);
        out.push(compute_merkle_root(&leaves[k..]));
    } else {
        build_subproof(m - k, &leaves[k..], false, out);
        out.push(compute_merkle_root(&leaves[..k]));
    }
}

/// Verify an RFC 6962 §2.1.2 / RFC 9162 §2.1.4.2 Merkle consistency proof between two tree heads.
pub fn verify_consistency_proof(
    old_size: u64,
    new_size: u64,
    old_root: &[u8; 32],
    new_root: &[u8; 32],
    proof_hashes: &[[u8; 32]],
) -> bool {
    if old_size > new_size {
        return false;
    }
    if old_size == 0 {
        return proof_hashes.is_empty() && *old_root == sha256(b"");
    }
    if old_size == new_size {
        return proof_hashes.is_empty() && old_root == new_root;
    }
    if proof_hashes.is_empty() {
        return false;
    }

    let mut fn_ = old_size - 1;
    let mut sn = new_size - 1;
    while (fn_ & 1) == 1 {
        fn_ >>= 1;
        sn >>= 1;
    }

    let (mut fr, mut sr, tail) = if old_size.is_power_of_two() {
        (*old_root, *old_root, proof_hashes)
    } else {
        (proof_hashes[0], proof_hashes[0], &proof_hashes[1..])
    };

    for c in tail {
        if sn == 0 {
            return false;
        }
        if (fn_ & 1) == 1 || fn_ == sn {
            fr = hash_node(c, &fr);
            sr = hash_node(c, &sr);
            if (fn_ & 1) == 0 {
                while fn_ != 0 && (fn_ & 1) == 0 {
                    fn_ >>= 1;
                    sn >>= 1;
                }
            }
        } else {
            sr = hash_node(&sr, c);
        }
        fn_ >>= 1;
        sn >>= 1;
    }

    sn == 0 && &fr == old_root && &sr == new_root
}

/* ==================== C2SP Checkpoint & 3f+1 Witness Quorum ==================== */

/// Encode bytes using standard RFC 4648 Base64 with `=` padding.
pub fn base64_encode(input: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(((input.len() + 2) / 3) * 4);
    let mut i = 0;
    while i < input.len() {
        let b0 = input[i] as u32;
        let b1 = if i + 1 < input.len() { input[i + 1] as u32 } else { 0 };
        let b2 = if i + 2 < input.len() { input[i + 2] as u32 } else { 0 };
        let triple = (b0 << 16) | (b1 << 8) | b2;

        out.push(TABLE[((triple >> 18) & 0x3f) as usize] as char);
        out.push(TABLE[((triple >> 12) & 0x3f) as usize] as char);
        if i + 1 < input.len() {
            out.push(TABLE[((triple >> 6) & 0x3f) as usize] as char);
        } else {
            out.push('=');
        }
        if i + 2 < input.len() {
            out.push(TABLE[(triple & 0x3f) as usize] as char);
        } else {
            out.push('=');
        }
        i += 3;
    }
    out
}

/// Strict RFC 4648 Base64 decoder.
pub fn base64_decode(input: &str) -> Option<Vec<u8>> {
    let bytes = input.as_bytes();
    if bytes.len() % 4 != 0 {
        return None;
    }
    let val = |c: u8| -> Option<u32> {
        match c {
            b'A'..=b'Z' => Some((c - b'A') as u32),
            b'a'..=b'z' => Some((c - b'a' + 26) as u32),
            b'0'..=b'9' => Some((c - b'0' + 52) as u32),
            b'+' => Some(62),
            b'/' => Some(63),
            _ => None,
        }
    };
    let mut out = Vec::with_capacity((bytes.len() / 4) * 3);
    let mut i = 0;
    while i < bytes.len() {
        let a = val(bytes[i])?;
        let b = val(bytes[i + 1])?;
        let pad2 = bytes[i + 2] == b'=';
        let pad3 = bytes[i + 3] == b'=';
        if pad2 && !pad3 {
            return None;
        }
        if (pad2 || pad3) && i + 4 != bytes.len() {
            return None;
        }
        let c = if pad2 { 0 } else { val(bytes[i + 2])? };
        let d = if pad3 { 0 } else { val(bytes[i + 3])? };
        let triple = (a << 18) | (b << 12) | (c << 6) | d;
        out.push(((triple >> 16) & 0xff) as u8);
        if !pad2 {
            out.push(((triple >> 8) & 0xff) as u8);
        }
        if !pad3 {
            out.push((triple & 0xff) as u8);
        }
        i += 4;
    }
    Some(out)
}

/// Parsed C2SP tlog-checkpoint body (`<origin>\n<tree_size>\n<root_hash_b64>\n`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct C2spCheckpoint {
    pub origin: String,
    pub tree_size: u64,
    pub root_hash: [u8; 32],
}

/// Format a canonical C2SP tlog-checkpoint body.
pub fn format_c2sp_checkpoint(origin: &str, tree_size: u64, root_hash: &[u8; 32]) -> String {
    format!("{origin}\n{tree_size}\n{}\n", base64_encode(root_hash))
}

/// Parse a C2SP tlog-checkpoint body (accepting standard Base64 or 64-char hex root hash).
pub fn parse_c2sp_checkpoint(body: &str) -> Option<C2spCheckpoint> {
    let mut lines = body.split('\n');
    let origin = lines.next()?.trim_end_matches('\r');
    let size_line = lines.next()?.trim_end_matches('\r');
    let hash_line = lines.next()?.trim_end_matches('\r');

    if origin.is_empty() || size_line.is_empty() || hash_line.is_empty() {
        return None;
    }
    let tree_size = size_line.parse::<u64>().ok()?;

    let decoded = if hash_line.len() == 64 {
        hex_to_bytes(hash_line)?
    } else {
        base64_decode(hash_line)?
    };
    if decoded.len() != 32 {
        return None;
    }
    let mut root_hash = [0u8; 32];
    root_hash.copy_from_slice(&decoded);

    Some(C2spCheckpoint {
        origin: origin.to_string(),
        tree_size,
        root_hash,
    })
}

/// Registered witness public key in a `3f + 1` C2SP roster.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WitnessKey {
    pub id: u32,
    pub pubkey: [u8; 32],
}

/// Witness Ed25519 cosignature over the exact C2SP checkpoint body bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WitnessCosig {
    pub witness_id: u32,
    pub signature: [u8; 64],
}

/// Detailed result of full C2SP checkpoint + Merkle + Ed25519 quorum verification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct C2spQuorumVerdict {
    pub checkpoint_parsed: bool,
    pub consistency_valid: bool,
    pub inclusion_valid: bool,
    pub duplicate_witnesses: u32,
    pub valid_sigs: u32,
    pub all_sigs_valid: bool,
    pub admitted: bool,
}

/// End-to-end C2SP witness quorum verifier: parses checkpoint, verifies Ed25519 signatures over
/// distinct witnesses (`>= 2f+1` of `n >= 3f+1`), verifies RFC 6962 consistency and inclusion
/// proofs, and checks the Pillar 53 `tlog_quorum_admit` gate.
#[allow(clippy::too_many_arguments)]
pub fn verify_c2sp_quorum(
    checkpoint_body: &str,
    prev_size: u64,
    prev_root: &[u8; 32],
    consistency_proof: &[[u8; 32]],
    leaf_data: &[u8],
    leaf_index: u64,
    inclusion_proof: &[[u8; 32]],
    roster: &[WitnessKey],
    max_byzantine_f: u32,
    cosigs: &[WitnessCosig],
) -> C2spQuorumVerdict {
    let Some(cp) = parse_c2sp_checkpoint(checkpoint_body) else {
        return C2spQuorumVerdict {
            checkpoint_parsed: false,
            consistency_valid: false,
            inclusion_valid: false,
            duplicate_witnesses: 0,
            valid_sigs: 0,
            all_sigs_valid: false,
            admitted: false,
        };
    };

    let consistency_valid = verify_consistency_proof(
        prev_size,
        cp.tree_size,
        prev_root,
        &cp.root_hash,
        consistency_proof,
    );
    let inclusion_valid = verify_inclusion_proof(
        leaf_data,
        leaf_index,
        cp.tree_size,
        inclusion_proof,
        &cp.root_hash,
    );

    let mut seen_ids: Vec<u32> = Vec::with_capacity(cosigs.len());
    let mut duplicate_witnesses: u32 = 0;
    let mut valid_sigs: u32 = 0;
    let mut all_sigs_valid = !cosigs.is_empty();

    for cosig in cosigs {
        if seen_ids.contains(&cosig.witness_id) {
            duplicate_witnesses = duplicate_witnesses.saturating_add(1);
            continue;
        }
        seen_ids.push(cosig.witness_id);

        let key = roster.iter().find(|w| w.id == cosig.witness_id);
        match key {
            Some(w) => {
                let v = ed25519_verify(&w.pubkey, checkpoint_body.as_bytes(), &cosig.signature);
                if v.verified {
                    valid_sigs = valid_sigs.saturating_add(1);
                } else {
                    all_sigs_valid = false;
                }
            }
            None => {
                all_sigs_valid = false;
            }
        }
    }

    let sizes_fit_u32 = prev_size <= u32::MAX as u64
        && cp.tree_size <= u32::MAX as u64
        && leaf_index <= u32::MAX as u64
        && roster.len() <= u32::MAX as usize;

    let admitted = sizes_fit_u32
        && tlog_quorum_admit(
            prev_size as u32,
            cp.tree_size as u32,
            leaf_index as u32,
            roster.len() as u32,
            max_byzantine_f,
            valid_sigs,
            duplicate_witnesses,
            consistency_valid,
            inclusion_valid,
            LEAF_HASH_PREFIX as u32,
            NODE_HASH_PREFIX as u32,
            all_sigs_valid,
        );

    C2spQuorumVerdict {
        checkpoint_parsed: true,
        consistency_valid,
        inclusion_valid,
        duplicate_witnesses,
        valid_sigs,
        all_sigs_valid,
        admitted,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ed25519::ed25519_sign_from_seed;

    #[test]
    fn merkle_inclusion_exhaustive_sizes_1_to_16() {
        let storage: Vec<Vec<u8>> = (0..16)
            .map(|i| format!("proofdojo-leaf-{i:02}").into_bytes())
            .collect();
        for size in 1..=16usize {
            let leaves: Vec<&[u8]> = storage[..size].iter().map(|v| v.as_slice()).collect();
            let root = compute_merkle_root(&leaves);
            for idx in 0..size {
                let proof = generate_inclusion_proof(&leaves, idx).unwrap();
                assert!(
                    verify_inclusion_proof(leaves[idx], idx as u64, size as u64, &proof, &root),
                    "valid inclusion failed for size={size}, idx={idx}"
                );
                // Tampered leaf data must fail
                let mut bad_leaf = leaves[idx].to_vec();
                bad_leaf[0] ^= 0xff;
                assert!(!verify_inclusion_proof(
                    &bad_leaf,
                    idx as u64,
                    size as u64,
                    &proof,
                    &root
                ));
                // Tampered proof node must fail
                if !proof.is_empty() {
                    let mut bad_proof = proof.clone();
                    bad_proof[0][0] ^= 0x01;
                    assert!(!verify_inclusion_proof(
                        leaves[idx],
                        idx as u64,
                        size as u64,
                        &bad_proof,
                        &root
                    ));
                }
            }
        }
    }

    #[test]
    fn merkle_consistency_exhaustive_pairs_1_to_16() {
        let storage: Vec<Vec<u8>> = (0..16)
            .map(|i| format!("consistency-entry-{i:02}").into_bytes())
            .collect();
        for new_size in 1..=16usize {
            let new_leaves: Vec<&[u8]> = storage[..new_size].iter().map(|v| v.as_slice()).collect();
            let new_root = compute_merkle_root(&new_leaves);
            for old_size in 1..=new_size {
                let old_root = compute_merkle_root(&new_leaves[..old_size]);
                let proof = generate_consistency_proof(&new_leaves, old_size).unwrap();
                assert!(
                    verify_consistency_proof(
                        old_size as u64,
                        new_size as u64,
                        &old_root,
                        &new_root,
                        &proof
                    ),
                    "valid consistency failed for old={old_size}, new={new_size}"
                );
                // Rollback (swapping old/new when old < new) must fail
                if old_size < new_size {
                    assert!(!verify_consistency_proof(
                        new_size as u64,
                        old_size as u64,
                        &new_root,
                        &old_root,
                        &proof
                    ));
                    // Tampered consistency proof must fail
                    let mut bad = proof.clone();
                    bad[0][31] ^= 0x80;
                    assert!(!verify_consistency_proof(
                        old_size as u64,
                        new_size as u64,
                        &old_root,
                        &new_root,
                        &bad
                    ));
                }
            }
        }
    }

    #[test]
    fn c2sp_quorum_accept_and_adversarial_rejects() {
        let entries: Vec<Vec<u8>> = (0..7)
            .map(|i| format!("receipt-{i}").into_bytes())
            .collect();
        let all_leaves: Vec<&[u8]> = entries.iter().map(|e| e.as_slice()).collect();
        let prev_root = compute_merkle_root(&all_leaves[..3]);
        let new_root = compute_merkle_root(&all_leaves);
        let cons_proof = generate_consistency_proof(&all_leaves, 3).unwrap();
        let incl_proof = generate_inclusion_proof(&all_leaves, 5).unwrap();

        let body = format_c2sp_checkpoint("proofdojo.org/tlog/v1", 7, &new_root);
        let parsed = parse_c2sp_checkpoint(&body).unwrap();
        assert_eq!(parsed.origin, "proofdojo.org/tlog/v1");
        assert_eq!(parsed.tree_size, 7);
        assert_eq!(parsed.root_hash, new_root);

        // 4 witnesses (n = 4 = 3f+1 for f = 1; quorum requires >= 3 distinct signatures)
        let seeds: [[u8; 32]; 4] = [[0x11; 32], [0x22; 32], [0x33; 32], [0x44; 32]];
        let mut roster = Vec::new();
        let mut sigs = Vec::new();
        for (idx, seed) in seeds.iter().enumerate() {
            let (pk, sig) = ed25519_sign_from_seed(seed, body.as_bytes());
            roster.push(WitnessKey {
                id: (idx + 1) as u32,
                pubkey: pk,
            });
            sigs.push(WitnessCosig {
                witness_id: (idx + 1) as u32,
                signature: sig,
            });
        }

        // 1. Valid 3-of-4 quorum -> ADMIT
        let ok = verify_c2sp_quorum(
            &body,
            3,
            &prev_root,
            &cons_proof,
            all_leaves[5],
            5,
            &incl_proof,
            &roster,
            1,
            &sigs[0..3],
        );
        assert!(ok.admitted);

        // 2. Duplicate witness Sybil attempt (w1, w1, w2 -> only 2 distinct, dup=1) -> REJECT
        let dup_sigs = [sigs[0], sigs[0], sigs[1]];
        let dup_res = verify_c2sp_quorum(
            &body,
            3,
            &prev_root,
            &cons_proof,
            all_leaves[5],
            5,
            &incl_proof,
            &roster,
            1,
            &dup_sigs,
        );
        assert_eq!(dup_res.duplicate_witnesses, 1);
        assert!(!dup_res.admitted);

        // 3. Under-quorum (2 < 2f+1 = 3) -> REJECT
        let under = verify_c2sp_quorum(
            &body,
            3,
            &prev_root,
            &cons_proof,
            all_leaves[5],
            5,
            &incl_proof,
            &roster,
            1,
            &sigs[0..2],
        );
        assert!(!under.admitted);

        // 4. Stale tree-size rollback (prev_size = 8 > new_size = 7) -> REJECT
        let rollback = verify_c2sp_quorum(
            &body,
            8,
            &prev_root,
            &cons_proof,
            all_leaves[5],
            5,
            &incl_proof,
            &roster,
            1,
            &sigs[0..3],
        );
        assert!(!rollback.admitted);

        // 5. Invalid Merkle inclusion proof -> REJECT
        let mut bad_incl = incl_proof.clone();
        bad_incl[0][0] ^= 0x55;
        let bad_merkle = verify_c2sp_quorum(
            &body,
            3,
            &prev_root,
            &cons_proof,
            all_leaves[5],
            5,
            &bad_incl,
            &roster,
            1,
            &sigs[0..3],
        );
        assert!(!bad_merkle.inclusion_valid);
        assert!(!bad_merkle.admitted);

        // 6. Forged witness signature -> REJECT
        let mut forged = sigs[0..3].to_vec();
        forged[2].signature[10] ^= 0x01;
        let bad_sig = verify_c2sp_quorum(
            &body,
            3,
            &prev_root,
            &cons_proof,
            all_leaves[5],
            5,
            &incl_proof,
            &roster,
            1,
            &forged,
        );
        assert!(!bad_sig.all_sigs_valid);
        assert!(!bad_sig.admitted);
    }
}
