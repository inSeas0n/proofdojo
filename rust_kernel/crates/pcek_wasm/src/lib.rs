#![deny(unsafe_op_in_unsafe_fn)]

//! WebAssembly C-ABI exports for `pcek_core` (Proof-Carrying Execution Kernel).
//! Zero unsafe blocks; all I/O flows through safe atomic byte buffers in `pcek_core`.

use pcek_core::ed25519::ed25519_verify;
use pcek_core::mastery::{
    generate_mastery_receipt, verify_mastery_receipt_json, MasteryReceiptInput,
};
use pcek_core::pcek::{
    crypto_receipt_admit, effective_cap_mask, eval_canonical_scenario, fsrs_lapse_stability_bps,
    fsrs_next_stability_bps, io_in_read, io_in_set, io_out_get, io_out_write,
    learning_mastery_admit, os_sandbox_admit, os_triple_jail_admit, oss_palomar7_admit,
    oss_palomar8_admit, pcek_teaching_credit as core_credit, teaching_gate_admit,
    tlog_quorum_admit, IO_IN_CAP, IO_OUT_CAP,
};
use pcek_core::refuto_k8::{eval_refuto_k8, RefutoK8Case};
use pcek_core::sha256::{pcek_domain_hash, sha256};
use pcek_core::tlog::{verify_consistency_proof, verify_inclusion_proof};
use pcek_core::vm::{exec_bytecode, exec_canonical};

#[no_mangle]
pub extern "C" fn pcek_in_set(idx: u32, byte: u32) {
    io_in_set(idx as usize, (byte & 0xff) as u8);
}

#[no_mangle]
pub extern "C" fn pcek_out_get(idx: u32) -> u32 {
    io_out_get(idx as usize) as u32
}

/// Hash `IN_BUF[0..len]` with FIPS 180-4 SHA-256 and write 32-byte digest into `OUT_BUF[0..32]`.
/// Returns `32` on success or `0` if `len > 4096`.
#[no_mangle]
pub extern "C" fn pcek_sha256(len: u32) -> u32 {
    let Some(data) = io_in_read(len as usize) else {
        return 0;
    };
    let digest = sha256(&data);
    io_out_write(&digest) as u32
}

/// Hash `"PCEK_V1\0" || IN_BUF[0..len]` with FIPS 180-4 SHA-256 into `OUT_BUF[0..32]`.
/// Returns `32` on success or `0` if `len > 4096`.
#[no_mangle]
pub extern "C" fn pcek_domain_sha256(len: u32) -> u32 {
    let Some(data) = io_in_read(len as usize) else {
        return 0;
    };
    let digest = pcek_domain_hash(&data);
    io_out_write(&digest) as u32
}

/// Strict RFC 8032 Ed25519 verification reading `IN_BUF`:
/// `[0..32]` = pubkey, `[32..96]` = signature, `[96..96 + msg_len]` = message.
/// Returns bitmask: bit0=verified, bit1=s_canonical, bit2=point_on_curve,
/// bit3=cofactor_clear, bit4=sig_len_ok, bit5=pubkey_len_ok.
#[no_mangle]
pub extern "C" fn pcek_ed25519_verify(msg_len: u32) -> u32 {
    let Some(total) = 96usize.checked_add(msg_len as usize) else {
        return 0;
    };
    if total > IO_IN_CAP {
        return 0;
    }
    let Some(buf) = io_in_read(total) else {
        return 0;
    };
    let pubkey = &buf[0..32];
    let sig = &buf[32..96];
    let msg = &buf[96..total];
    ed25519_verify(pubkey, msg, sig).to_bitmask()
}

/// Verify RFC 6962 Merkle inclusion proof reading `IN_BUF`:
/// `[0..leaf_len]` = leaf_data, `[leaf_len..leaf_len+32]` = expected_root,
/// `[leaf_len+32..leaf_len+32+proof_count*32]` = proof hashes.
/// Returns `1` if valid, `0` otherwise.
#[no_mangle]
pub extern "C" fn pcek_tlog_verify_inclusion(
    leaf_len: u32,
    leaf_index: u32,
    tree_size: u32,
    proof_count: u32,
) -> u32 {
    let ll = leaf_len as usize;
    let pc = proof_count as usize;
    let Some(proof_bytes) = pc.checked_mul(32) else {
        return 0;
    };
    let Some(root_end) = ll.checked_add(32) else {
        return 0;
    };
    let Some(total) = root_end.checked_add(proof_bytes) else {
        return 0;
    };
    if total > IO_IN_CAP {
        return 0;
    }
    let Some(buf) = io_in_read(total) else {
        return 0;
    };
    let leaf = &buf[0..ll];
    let mut expected_root = [0u8; 32];
    expected_root.copy_from_slice(&buf[ll..root_end]);
    let mut proof = Vec::with_capacity(pc);
    for i in 0..pc {
        let mut h = [0u8; 32];
        let start = root_end + i * 32;
        h.copy_from_slice(&buf[start..start + 32]);
        proof.push(h);
    }
    verify_inclusion_proof(leaf, leaf_index as u64, tree_size as u64, &proof, &expected_root) as u32
}

/// Verify RFC 6962 Merkle consistency proof reading `IN_BUF`:
/// `[0..32]` = old_root, `[32..64]` = new_root, `[64..64+proof_count*32]` = proof hashes.
/// Returns `1` if valid, `0` otherwise.
#[no_mangle]
pub extern "C" fn pcek_tlog_verify_consistency(
    old_size: u32,
    new_size: u32,
    proof_count: u32,
) -> u32 {
    let pc = proof_count as usize;
    let Some(proof_bytes) = pc.checked_mul(32) else {
        return 0;
    };
    let Some(total) = 64usize.checked_add(proof_bytes) else {
        return 0;
    };
    if total > IO_IN_CAP {
        return 0;
    }
    let Some(buf) = io_in_read(total) else {
        return 0;
    };
    let mut old_root = [0u8; 32];
    let mut new_root = [0u8; 32];
    old_root.copy_from_slice(&buf[0..32]);
    new_root.copy_from_slice(&buf[32..64]);
    let mut proof = Vec::with_capacity(pc);
    for i in 0..pc {
        let mut h = [0u8; 32];
        let start = 64 + i * 32;
        h.copy_from_slice(&buf[start..start + 32]);
        proof.push(h);
    }
    verify_consistency_proof(old_size as u64, new_size as u64, &old_root, &new_root, &proof) as u32
}

/// Pillar 53 Gate 3 TLog quorum check.
/// `flags`: bit0=consistency_valid, bit1=inclusion_valid, bit2=leaf_tag_is_0,
/// bit3=inner_tag_is_1, bit4=all_sigs_valid (`0x1F` = all valid).
#[no_mangle]
pub extern "C" fn pcek_tlog_quorum_check(
    n: u32,
    f: u32,
    q: u32,
    dup: u32,
    old_sz: u32,
    new_sz: u32,
    leaf_idx: u32,
    flags: u32,
) -> u32 {
    let consistency_valid = (flags & 0x01) != 0;
    let inclusion_valid = (flags & 0x02) != 0;
    let leaf_tag = if (flags & 0x04) != 0 { 0 } else { 1 };
    let inner_tag = if (flags & 0x08) != 0 { 1 } else { 0 };
    let all_sigs_valid = (flags & 0x10) != 0;
    tlog_quorum_admit(
        old_sz,
        new_sz,
        leaf_idx,
        n,
        f,
        q,
        dup,
        consistency_valid,
        inclusion_valid,
        leaf_tag,
        inner_tag,
        all_sigs_valid,
    ) as u32
}

#[no_mangle]
pub extern "C" fn pcek_effective_cap_mask(parent_cap: u32, child_cap: u32) -> u32 {
    effective_cap_mask(parent_cap, child_cap)
}

/// Pillar 53 Gate 1 OS sandbox admission.
/// `flags`: bit0=no_new_privs, bit1=seccomp_enabled, bit2=denied_syscalls_blocked,
/// bit3=sealed_write_denied (`0x0F` = all valid).
#[no_mangle]
pub extern "C" fn pcek_os_sandbox_admit(
    seals: u32,
    parent_cap: u32,
    child_cap: u32,
    req_cap: u32,
    flags: u32,
) -> u32 {
    os_sandbox_admit(
        seals,
        parent_cap,
        child_cap,
        req_cap,
        (flags & 0x01) != 0,
        (flags & 0x02) != 0,
        (flags & 0x04) != 0,
        (flags & 0x08) != 0,
    ) as u32
}

/// Pillar 53 Gate 2 Crypto receipt admission.
/// `flags`: bit0=domain_tag_ok, bit1=s_canonical, bit2=point_on_curve,
/// bit3=cofactor_clear, bit4=ed25519_verified, bit5=digest_matches (`0x3F` = all valid).
#[no_mangle]
pub extern "C" fn pcek_crypto_receipt_admit(sig_len: u32, pub_key_len: u32, flags: u32) -> u32 {
    crypto_receipt_admit(
        sig_len,
        pub_key_len,
        (flags & 0x01) != 0,
        (flags & 0x02) != 0,
        (flags & 0x04) != 0,
        (flags & 0x08) != 0,
        (flags & 0x10) != 0,
        (flags & 0x20) != 0,
    ) as u32
}

#[no_mangle]
pub extern "C" fn pcek_fsrs_next_stability(stab_bps: u32, ret_bps: u32, gain_bps: u32) -> u32 {
    fsrs_next_stability_bps(stab_bps, ret_bps, gain_bps)
}

#[no_mangle]
pub extern "C" fn pcek_fsrs_lapse_stability(stab_bps: u32, retain_bps: u32) -> u32 {
    fsrs_lapse_stability_bps(stab_bps, retain_bps)
}

#[no_mangle]
pub extern "C" fn pcek_learning_admit(
    prereq: u32,
    mastered: u32,
    target_bit: u32,
    stab_before: u32,
    stab_after: u32,
    ret_bps: u32,
    gain_bps: u32,
    recalled: u32,
) -> u32 {
    learning_mastery_admit(
        prereq,
        mastered,
        target_bit,
        stab_before,
        stab_after,
        ret_bps,
        gain_bps,
        recalled != 0,
    ) as u32
}

/// Pillar 53 Gate 5 teaching credit: returns `0x8000_0000 | credit` if admitted, else `0`.
#[no_mangle]
pub extern "C" fn pcek_teaching_credit(
    ce_trig: u32,
    ce_hash: u32,
    ce_round: u32,
    proof_round: u32,
    leaked: u32,
    hint_tier: u32,
    max_hint: u32,
    rate_bps: u32,
    zpd_min: u32,
    zpd_max: u32,
    raw_credit: u32,
    max_credit: u32,
) -> u32 {
    let admitted = teaching_gate_admit(
        ce_trig != 0,
        ce_hash,
        ce_round,
        proof_round,
        leaked != 0,
        hint_tier,
        max_hint,
        rate_bps,
        zpd_min,
        zpd_max,
    );
    if !admitted {
        return 0;
    }
    let credit = core_credit(
        ce_trig != 0,
        ce_hash,
        ce_round,
        proof_round,
        leaked != 0,
        hint_tier,
        max_hint,
        rate_bps,
        zpd_min,
        zpd_max,
        raw_credit,
        max_credit,
    );
    0x8000_0000 | (credit & 0x7fff_ffff)
}

/// Pillar 53 Gate 6 Open Source Palomar 7-kernel + Dual-TCB + mutant + zero-dep check.
/// Bit-exact with `ConstellationCore.ProofCarryingExecKernel.ossPalomar7Admit`:
/// `k15 == 5`, `k6_smug == 0`, `k7_init == 0`, `k7_crit == 0`, `tcb_bps <= 500`,
/// `mut_total > 0 && mut_caught == mut_total`, `ext_deps == 0`.
#[no_mangle]
pub extern "C" fn pcek_oss_admit(
    k15: u32,
    k6_smug: u32,
    k7_init: u32,
    k7_crit: u32,
    tcb_bps: u32,
    mut_caught: u32,
    mut_total: u32,
    ext_deps: u32,
) -> u32 {
    oss_palomar7_admit(
        k15,
        k6_smug,
        k7_init,
        k7_crit,
        tcb_bps,
        mut_caught,
        mut_total,
        ext_deps,
    ) as u32
}

/// Evaluate canonical Pillar 53 parity scenario `scenario_id` (0..15).
/// Returns `1` if admitted, `0` if rejected, `0xFFFF_FFFF` if unknown ID.
#[no_mangle]
pub extern "C" fn pcek_eval_scenario(scenario_id: u32) -> u32 {
    match eval_canonical_scenario(scenario_id) {
        Some(true) => 1,
        Some(false) => 0,
        None => 0xffff_ffff,
    }
}

/// Pillar 53 Gate 1B: OS Triple-Jail (`memfd 0xF` + cap attenuation + NNP + seccomp + Landlock + RO mmap).
/// `flags`: bit0=no_new_privs, bit1=seccomp_enabled, bit2=denied_syscalls_blocked,
/// bit3=sealed_write_denied, bit4=landlock_fs_restricted, bit5=sealed_code_mmap_read_only (`0x3F` = all valid).
#[no_mangle]
pub extern "C" fn pcek_os_triple_jail_admit(
    seals: u32,
    parent_cap: u32,
    child_cap: u32,
    req_cap: u32,
    flags: u32,
) -> u32 {
    os_triple_jail_admit(
        seals,
        parent_cap,
        child_cap,
        req_cap,
        (flags & 0x01) != 0,
        (flags & 0x02) != 0,
        (flags & 0x04) != 0,
        (flags & 0x08) != 0,
        (flags & 0x10) != 0,
        (flags & 0x20) != 0,
    ) as u32
}

/// Pillar 53 Gate 6B: Palomar 8/8 admission (`oss_palomar7_admit` + `k8_vacuity == 0`).
#[no_mangle]
pub extern "C" fn pcek_oss_palomar8_admit(
    k15: u32,
    k6_smug: u32,
    k7_init: u32,
    k7_crit: u32,
    tcb_bps: u32,
    mut_caught: u32,
    mut_total: u32,
    ext_deps: u32,
    k8_vacuity: u32,
) -> u32 {
    oss_palomar8_admit(
        k15,
        k6_smug,
        k7_init,
        k7_crit,
        tcb_bps,
        mut_caught,
        mut_total,
        ext_deps,
        k8_vacuity,
    ) as u32
}

fn write_vm_outcome_to_out_buf(res: Result<pcek_core::vm::VmOk, pcek_core::vm::VmError>) -> u32 {
    let mut out = [0u8; 16];
    let status = match res {
        Ok(ok) => {
            out[0..8].copy_from_slice(&ok.val.to_le_bytes());
            out[8..12].copy_from_slice(&ok.steps.to_le_bytes());
            0u32
        }
        Err(err) => err.code(),
    };
    out[12..16].copy_from_slice(&status.to_le_bytes());
    io_out_write(&out);
    status
}

/// Execute raw 8-opcode VM bytecode stored in `IN_BUF[0..code_len]` with `fuel`.
/// Writes 16-byte result to `OUT_BUF[0..16]`: `[0..8]` = `val` (u64 LE), `[8..12]` = `steps` (u32 LE),
/// `[12..16]` = `status` (u32 LE: `0=Ok, 1=OutOfFuel, 2=StackUnderflow, 3=StackOverflow, 4=InvalidPc, 5=InvalidOpcode`).
/// Returns `status` directly.
#[no_mangle]
pub extern "C" fn pcek_vm_exec(code_len: u32, fuel: u32) -> u32 {
    let Some(code) = io_in_read(code_len as usize) else {
        return write_vm_outcome_to_out_buf(Err(pcek_core::vm::VmError::InvalidOpcode));
    };
    write_vm_outcome_to_out_buf(exec_bytecode(&code, fuel))
}

/// Execute canonical 8-opcode VM program (`prog_id = 1` -> `42`, `10` steps; `prog_id = 2` -> `184`, `8` steps).
/// Writes 16-byte result to `OUT_BUF[0..16]` and returns `status` (`0=Ok`, `1=OutOfFuel`, ...).
#[no_mangle]
pub extern "C" fn pcek_vm_exec_canonical(prog_id: u32, fuel: u32) -> u32 {
    write_vm_outcome_to_out_buf(exec_canonical(prog_id, fuel))
}

/// Evaluate browser-executable Refuto Kernel `#8` case (`0=v01, 1=v02, 2=v03, 3=clean`).
/// Writes structured UTF-8 JSON report into `OUT_BUF[0..len]` and returns `len` (`0` if invalid `case_id`).
#[no_mangle]
pub extern "C" fn pcek_refuto_k8_eval_json(case_id: u32) -> u32 {
    let Some(case) = RefutoK8Case::from_u32(case_id) else {
        return 0;
    };
    let json = eval_refuto_k8(case).to_json();
    let bytes = json.as_bytes();
    if bytes.len() > IO_OUT_CAP {
        return 0;
    }
    io_out_write(bytes) as u32
}

/// Evaluate Refuto Kernel `#8` case (`0=v01, 1=v02, 2=v03, 3=clean`) and return status code:
/// `0=PASS_REFUTO_CLEAN`, `1=refuted_triv_true_pos`, `2=refuted_triv_false_neg`,
/// `3=refuted_padoa_underconstrained`, `0xFFFF_FFFF=invalid_case`.
#[no_mangle]
pub extern "C" fn pcek_refuto_k8_status(case_id: u32) -> u32 {
    match RefutoK8Case::from_u32(case_id) {
        Some(case) => eval_refuto_k8(case).verdict.code(),
        None => 0xffff_ffff,
    }
}

/// Generate an offline portable cryptographic mastery receipt JSON into `OUT_BUF`.
/// Expects `IN_BUF[0..learner_len]` = UTF-8 `learner_id`, and
/// `IN_BUF[learner_len..learner_len+16]` = 16-char lowercase hex `wasm_sha256_prefix`.
/// Returns byte length written into `OUT_BUF` (`0` on invalid input).
#[no_mangle]
pub extern "C" fn pcek_mastery_receipt_generate(
    learner_len: u32,
    completed_labs_mask: u32,
    counterexample_witness_hash: u32,
    fsrs_stability_bps: u32,
    k8_traps_caught: u32,
) -> u32 {
    let ll = learner_len as usize;
    let Some(total) = ll.checked_add(16) else {
        return 0;
    };
    if total > IO_IN_CAP {
        return 0;
    }
    let Some(buf) = io_in_read(total) else {
        return 0;
    };
    let Ok(learner_id) = core::str::from_utf8(&buf[0..ll]) else {
        return 0;
    };
    let Ok(wasm_prefix) = core::str::from_utf8(&buf[ll..total]) else {
        return 0;
    };
    let inp = MasteryReceiptInput {
        learner_id: learner_id.to_string(),
        completed_labs_mask,
        counterexample_witness_hash,
        fsrs_stability_bps,
        wasm_sha256_prefix: wasm_prefix.to_string(),
        k8_traps_caught,
    };
    let Some(rcpt) = generate_mastery_receipt(&inp) else {
        return 0;
    };
    let json = rcpt.to_json();
    let bytes = json.as_bytes();
    if bytes.len() > IO_OUT_CAP {
        return 0;
    }
    io_out_write(bytes) as u32
}

/// Verify a portable cryptographic mastery receipt JSON stored in `IN_BUF[0..json_len]`.
/// Returns `1` if schema, bounds, domain-separated `0x03` SHA-256, and RFC 6962 `0x00` Merkle leaf
/// all verify cleanly; `0` otherwise.
#[no_mangle]
pub extern "C" fn pcek_mastery_receipt_verify(json_len: u32) -> u32 {
    let Some(buf) = io_in_read(json_len as usize) else {
        return 0;
    };
    let Ok(json) = core::str::from_utf8(&buf) else {
        return 0;
    };
    verify_mastery_receipt_json(json) as u32
}
