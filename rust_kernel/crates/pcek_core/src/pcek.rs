//! Pillar 53 `ProofCarryingExecKernel` bit-exact 6-pillar state machine and lock-free atomic I/O buffers.
//! Zero external crates, `#![forbid(unsafe_code)]` enforced at crate root.

use core::sync::atomic::{AtomicU8, Ordering};

/// Maximum input buffer capacity for safe WASM byte transfer (4096 bytes).
pub const IO_IN_CAP: usize = 4096;
/// Maximum output buffer capacity for safe WASM byte transfer (1024 bytes).
pub const IO_OUT_CAP: usize = 1024;

#[allow(clippy::declare_interior_mutable_const)]
const ZERO_U8: AtomicU8 = AtomicU8::new(0);

static IN_BUF: [AtomicU8; IO_IN_CAP] = [ZERO_U8; IO_IN_CAP];
static OUT_BUF: [AtomicU8; IO_OUT_CAP] = [ZERO_U8; IO_OUT_CAP];

/// Safely write one byte into the shared atomic input buffer (`idx < 4096`).
pub fn io_in_set(idx: usize, byte: u8) {
    if idx < IO_IN_CAP {
        IN_BUF[idx].store(byte, Ordering::Relaxed);
    }
}

/// Safely read `len` bytes from the shared atomic input buffer into a `Vec<u8>`.
pub fn io_in_read(len: usize) -> Option<Vec<u8>> {
    if len > IO_IN_CAP {
        return None;
    }
    let mut out = Vec::with_capacity(len);
    for slot in &IN_BUF[..len] {
        out.push(slot.load(Ordering::Relaxed));
    }
    Some(out)
}

/// Safely copy a slice into the shared atomic output buffer (`data.len() <= IO_OUT_CAP`).
pub fn io_out_write(data: &[u8]) -> usize {
    let n = data.len().min(IO_OUT_CAP);
    for i in 0..n {
        OUT_BUF[i].store(data[i], Ordering::Relaxed);
    }
    n
}

/// Safely read one byte from the shared atomic output buffer (`idx < IO_OUT_CAP`, else `0`).
pub fn io_out_get(idx: usize) -> u8 {
    if idx < IO_OUT_CAP {
        OUT_BUF[idx].load(Ordering::Relaxed)
    } else {
        0
    }
}

/* ==================== Pillar 1: OS Sandbox (memfd_seal + seccomp-BPF + Cap Attenuation) ==================== */

/// Effective 8-bit capability mask after monotonic attenuation.
pub fn effective_cap_mask(parent: u32, child: u32) -> u32 {
    (parent & 0xFF) & (child & 0xFF)
}

/// Pillar 53 Gate 1: Linux `memfd_seal` (0xF) + capability attenuation + `no_new_privs` + seccomp-BPF.
#[allow(clippy::too_many_arguments)]
pub fn os_sandbox_admit(
    seals: u32,
    parent_cap: u32,
    child_cap: u32,
    req_cap: u32,
    no_new_privs: bool,
    seccomp_enabled: bool,
    denied_syscalls_blocked: bool,
    sealed_write_denied: bool,
) -> bool {
    let eff = effective_cap_mask(parent_cap, child_cap);
    (seals & 0xF) == 0xF
        && ((req_cap & !eff) & 0xFF) == 0
        && no_new_privs
        && seccomp_enabled
        && denied_syscalls_blocked
        && sealed_write_denied
}

/// Pillar 53 Gate 1B: OS Triple-Jail (`os_sandbox_admit` + Landlock FS + sealed RO code `mmap`).
#[allow(clippy::too_many_arguments)]
pub fn os_triple_jail_admit(
    seals: u32,
    parent_cap: u32,
    child_cap: u32,
    req_cap: u32,
    no_new_privs: bool,
    seccomp_enabled: bool,
    denied_syscalls_blocked: bool,
    sealed_write_denied: bool,
    landlock_fs_restricted: bool,
    sealed_code_mmap_read_only: bool,
) -> bool {
    os_sandbox_admit(
        seals,
        parent_cap,
        child_cap,
        req_cap,
        no_new_privs,
        seccomp_enabled,
        denied_syscalls_blocked,
        sealed_write_denied,
    ) && landlock_fs_restricted
        && sealed_code_mmap_read_only
}

/* ==================== Pillar 2: Crypto Receipt (Strict RFC 8032 Ed25519 + SHA-256) ==================== */

/// Pillar 53 Gate 2: Cryptographic receipt admission (length, domain tag, canonical S, curve, cofactor, sig, digest).
#[allow(clippy::too_many_arguments)]
pub fn crypto_receipt_admit(
    sig_len: u32,
    pub_key_len: u32,
    domain_tag_ok: bool,
    s_canonical: bool,
    point_on_curve: bool,
    cofactor_clear: bool,
    ed25519_verified: bool,
    digest_matches: bool,
) -> bool {
    sig_len == 64
        && pub_key_len == 32
        && domain_tag_ok
        && s_canonical
        && point_on_curve
        && cofactor_clear
        && ed25519_verified
        && digest_matches
}

/* ==================== Pillar 3: Decentralized Transparency Log (C2SP + 3f+1 Quorum) ==================== */

/// Pillar 53 Gate 3: Append-only RFC 6962 / C2SP Merkle inclusion + consistency + `3f+1` witness quorum.
#[allow(clippy::too_many_arguments)]
pub fn tlog_quorum_admit(
    old_size: u32,
    new_size: u32,
    leaf_idx: u32,
    n: u32,
    f: u32,
    q: u32,
    dup: u32,
    consistency_valid: bool,
    inclusion_valid: bool,
    leaf_tag: u32,
    inner_tag: u32,
    all_sigs_valid: bool,
) -> bool {
    let n64 = n as u64;
    let f64 = f as u64;
    let q64 = q as u64;
    old_size <= new_size
        && new_size > 0
        && leaf_idx < new_size
        && (3 * f64 + 1) <= n64
        && (2 * f64 + 1) <= q64
        && q64 <= n64
        && dup == 0
        && consistency_valid
        && inclusion_valid
        && leaf_tag == 0
        && inner_tag == 1
        && all_sigs_valid
}

/* ==================== Pillar 4: Learning FSRS Mastery & Outer Fringe ==================== */

/// Exact integer FSRS post-recall stability update in basis points (capped at 365,000 bps = 365 days).
pub fn fsrs_next_stability_bps(stab: u32, ret: u32, gain: u32) -> u32 {
    let diff = 10_000u128.saturating_sub(ret as u128);
    let delta = ((stab as u128) * diff * (gain as u128)) / 100_000_000u128;
    let next = (stab as u128) + delta + 1;
    if next > 365_000 {
        365_000
    } else {
        next as u32
    }
}

/// Exact integer FSRS lapse stability update in basis points (floored at 100 bps).
pub fn fsrs_lapse_stability_bps(stab: u32, retain: u32) -> u32 {
    let next = ((stab as u128) * (retain as u128)) / 10_000u128;
    let clamped = if next > u32::MAX as u128 {
        u32::MAX
    } else {
        next as u32
    };
    if clamped < 100 {
        100
    } else {
        clamped
    }
}

/// Pillar 53 Gate 4: Doignon-Falmagne outer-fringe prerequisites + FSRS stability update admission.
#[allow(clippy::too_many_arguments)]
pub fn learning_mastery_admit(
    prereq: u32,
    mastered: u32,
    target_bit: u32,
    stab_before: u32,
    stab_after: u32,
    ret_bps: u32,
    gain_bps: u32,
    recalled: bool,
) -> bool {
    let missing_prereqs = (prereq & !mastered) & 0xFFFF;
    let already_mastered = (target_bit & mastered) & 0xFFFF;
    missing_prereqs == 0
        && target_bit > 0
        && already_mastered == 0
        && (100..=365_000).contains(&stab_before)
        && ret_bps <= 10_000
        && recalled
        && stab_after == fsrs_next_stability_bps(stab_before, ret_bps, gain_bps)
}

/* ==================== Pillar 5: Teaching Counterexample-First Pedagogy & ZPD ==================== */

/// Pillar 53 Gate 5: Counterexample-first ordering, zero proof leakage, hint cap, and ZPD band check.
#[allow(clippy::too_many_arguments)]
pub fn teaching_gate_admit(
    ce_triggered: bool,
    ce_hash: u32,
    ce_round: u32,
    proof_round: u32,
    leaked: bool,
    hint_tier: u32,
    max_hint: u32,
    rate_bps: u32,
    zpd_min: u32,
    zpd_max: u32,
) -> bool {
    ce_triggered
        && ce_hash != 0
        && ce_round < proof_round
        && !leaked
        && hint_tier <= max_hint
        && zpd_min <= rate_bps
        && rate_bps <= zpd_max
        && zpd_max <= 10_000
}

/// Bounded mastery credit: strictly `0` whenever `teaching_gate_admit` fails; otherwise `min(raw, max)`.
#[allow(clippy::too_many_arguments)]
pub fn pcek_teaching_credit(
    ce_triggered: bool,
    ce_hash: u32,
    ce_round: u32,
    proof_round: u32,
    leaked: bool,
    hint_tier: u32,
    max_hint: u32,
    rate_bps: u32,
    zpd_min: u32,
    zpd_max: u32,
    raw_credit: u32,
    max_credit: u32,
) -> u32 {
    if teaching_gate_admit(
        ce_triggered,
        ce_hash,
        ce_round,
        proof_round,
        leaked,
        hint_tier,
        max_hint,
        rate_bps,
        zpd_min,
        zpd_max,
    ) {
        raw_credit.min(max_credit)
    } else {
        0
    }
}

/* ==================== Pillar 6: Open Source Palomar 7-Kernel + Zero-Dep Gate ==================== */

/// Pillar 53 Gate 6: Palomar Kernels #1-#5 (`== 5`), Kernel #6 zero-smuggle (`== 0`),
/// Kernel #7 zero pre-import init hits (`== 0`) and zero trust-critical violations (`== 0`),
/// Dual-TCB `<= 500 bps` (`<= 5%`), 100% mutant kill (`mutants_total > 0 && caught == total`),
/// and zero external dependencies (`== 0`). Bit-exact with `ConstellationCore.ProofCarryingExecKernel.ossPalomar7Admit`.
#[allow(clippy::too_many_arguments)]
pub fn oss_palomar7_admit(
    k1_to_5_passed: u32,
    k6_smuggled: u32,
    k7_init_hits: u32,
    k7_trust_critical_violations: u32,
    dual_tcb_bps: u32,
    mutants_caught: u32,
    mutants_total: u32,
    external_deps: u32,
) -> bool {
    k1_to_5_passed == 5
        && k6_smuggled == 0
        && k7_init_hits == 0
        && k7_trust_critical_violations == 0
        && dual_tcb_bps <= 500
        && mutants_total > 0
        && mutants_caught == mutants_total
        && external_deps == 0
}

/// Pillar 53 Gate 6B: Palomar 8/8 admission (`oss_palomar7_admit` + zero Refuto K8 vacuity findings).
#[allow(clippy::too_many_arguments)]
pub fn oss_palomar8_admit(
    k1_to_5_passed: u32,
    k6_smuggled: u32,
    k7_init_hits: u32,
    k7_trust_critical_violations: u32,
    dual_tcb_bps: u32,
    mutants_caught: u32,
    mutants_total: u32,
    external_deps: u32,
    k8_refuto_vacuity_count: u32,
) -> bool {
    oss_palomar7_admit(
        k1_to_5_passed,
        k6_smuggled,
        k7_init_hits,
        k7_trust_critical_violations,
        dual_tcb_bps,
        mutants_caught,
        mutants_total,
        external_deps,
    ) && k8_refuto_vacuity_count == 0
}

/* ==================== Unified 6-Pillar Bundle State ==================== */

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OsGateInput {
    pub seals: u32,
    pub parent_cap: u32,
    pub child_cap: u32,
    pub req_cap: u32,
    pub no_new_privs: bool,
    pub seccomp_enabled: bool,
    pub denied_syscalls_blocked: bool,
    pub sealed_write_denied: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CryptoGateInput {
    pub sig_len: u32,
    pub pub_key_len: u32,
    pub domain_tag_ok: bool,
    pub s_canonical: bool,
    pub point_on_curve: bool,
    pub cofactor_clear: bool,
    pub ed25519_verified: bool,
    pub digest_matches: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TlogGateInput {
    pub old_size: u32,
    pub new_size: u32,
    pub leaf_idx: u32,
    pub n: u32,
    pub f: u32,
    pub q: u32,
    pub dup: u32,
    pub consistency_valid: bool,
    pub inclusion_valid: bool,
    pub leaf_tag: u32,
    pub inner_tag: u32,
    pub all_sigs_valid: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LearningGateInput {
    pub prereq: u32,
    pub mastered: u32,
    pub target_bit: u32,
    pub stab_before: u32,
    pub stab_after: u32,
    pub ret_bps: u32,
    pub gain_bps: u32,
    pub recalled: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TeachingGateInput {
    pub ce_triggered: bool,
    pub ce_hash: u32,
    pub ce_round: u32,
    pub proof_round: u32,
    pub leaked: bool,
    pub hint_tier: u32,
    pub max_hint: u32,
    pub rate_bps: u32,
    pub zpd_min: u32,
    pub zpd_max: u32,
    pub raw_credit: u32,
    pub max_credit: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OssGateInput {
    pub k1_to_5_passed: u32,
    pub k6_smuggled: u32,
    pub k7_init_hits: u32,
    pub k7_trust_critical_violations: u32,
    pub dual_tcb_bps: u32,
    pub mutants_caught: u32,
    pub mutants_total: u32,
    pub external_deps: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PcekBundle {
    pub os: OsGateInput,
    pub crypto: CryptoGateInput,
    pub tlog: TlogGateInput,
    pub learning: LearningGateInput,
    pub teaching: TeachingGateInput,
    pub oss: OssGateInput,
}

/// Unified Pillar 53 6-pillar bundle admission predicate.
pub fn pcek_bundle_admit(b: &PcekBundle) -> bool {
    os_sandbox_admit(
        b.os.seals,
        b.os.parent_cap,
        b.os.child_cap,
        b.os.req_cap,
        b.os.no_new_privs,
        b.os.seccomp_enabled,
        b.os.denied_syscalls_blocked,
        b.os.sealed_write_denied,
    ) && crypto_receipt_admit(
        b.crypto.sig_len,
        b.crypto.pub_key_len,
        b.crypto.domain_tag_ok,
        b.crypto.s_canonical,
        b.crypto.point_on_curve,
        b.crypto.cofactor_clear,
        b.crypto.ed25519_verified,
        b.crypto.digest_matches,
    ) && tlog_quorum_admit(
        b.tlog.old_size,
        b.tlog.new_size,
        b.tlog.leaf_idx,
        b.tlog.n,
        b.tlog.f,
        b.tlog.q,
        b.tlog.dup,
        b.tlog.consistency_valid,
        b.tlog.inclusion_valid,
        b.tlog.leaf_tag,
        b.tlog.inner_tag,
        b.tlog.all_sigs_valid,
    ) && learning_mastery_admit(
        b.learning.prereq,
        b.learning.mastered,
        b.learning.target_bit,
        b.learning.stab_before,
        b.learning.stab_after,
        b.learning.ret_bps,
        b.learning.gain_bps,
        b.learning.recalled,
    ) && teaching_gate_admit(
        b.teaching.ce_triggered,
        b.teaching.ce_hash,
        b.teaching.ce_round,
        b.teaching.proof_round,
        b.teaching.leaked,
        b.teaching.hint_tier,
        b.teaching.max_hint,
        b.teaching.rate_bps,
        b.teaching.zpd_min,
        b.teaching.zpd_max,
    ) && oss_palomar7_admit(
        b.oss.k1_to_5_passed,
        b.oss.k6_smuggled,
        b.oss.k7_init_hits,
        b.oss.k7_trust_critical_violations,
        b.oss.dual_tcb_bps,
        b.oss.mutants_caught,
        b.oss.mutants_total,
        b.oss.external_deps,
    )
}

/// Canonical clean Pillar 53 6-pillar bundle bit-exact with `ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle`.
pub fn canonical_bundle() -> PcekBundle {
    let stab_before = 1200;
    let ret_bps = 7000;
    let gain_bps = 18_000;
    let stab_after = fsrs_next_stability_bps(stab_before, ret_bps, gain_bps);
    PcekBundle {
        os: OsGateInput {
            seals: 15,
            parent_cap: 7,
            child_cap: 5,
            req_cap: 5,
            no_new_privs: true,
            seccomp_enabled: true,
            denied_syscalls_blocked: true,
            sealed_write_denied: true,
        },
        crypto: CryptoGateInput {
            sig_len: 64,
            pub_key_len: 32,
            domain_tag_ok: true,
            s_canonical: true,
            point_on_curve: true,
            cofactor_clear: true,
            ed25519_verified: true,
            digest_matches: true,
        },
        tlog: TlogGateInput {
            old_size: 10,
            new_size: 16,
            leaf_idx: 12,
            n: 4,
            f: 1,
            q: 3,
            dup: 0,
            consistency_valid: true,
            inclusion_valid: true,
            leaf_tag: 0,
            inner_tag: 1,
            all_sigs_valid: true,
        },
        learning: LearningGateInput {
            prereq: 7,
            mastered: 7,
            target_bit: 8,
            stab_before,
            stab_after,
            ret_bps,
            gain_bps,
            recalled: true,
        },
        teaching: TeachingGateInput {
            ce_triggered: true,
            ce_hash: 104_729,
            ce_round: 1,
            proof_round: 2,
            leaked: false,
            hint_tier: 1,
            max_hint: 3,
            rate_bps: 7200,
            zpd_min: 5000,
            zpd_max: 8500,
            raw_credit: 15,
            max_credit: 20,
        },
        oss: OssGateInput {
            k1_to_5_passed: 5,
            k6_smuggled: 0,
            k7_init_hits: 0,
            k7_trust_critical_violations: 0,
            dual_tcb_bps: 340,
            mutants_caught: 20,
            mutants_total: 20,
            external_deps: 0,
        },
    }
}

/// Canonical Pillar 53 parity scenario catalog (16 deterministic accept/reject cases across all 6 pillars).
pub struct ParityScenario {
    pub id: &'static str,
    pub pillar: &'static str,
    pub bundle: PcekBundle,
    pub expected: bool,
}

pub fn canonical_parity_scenarios() -> Vec<ParityScenario> {
    let base = canonical_bundle();

    let mut s_os_unsealed = base;
    s_os_unsealed.os.seals = 0x07;

    let mut s_os_cap_escalate = base;
    s_os_cap_escalate.os.req_cap = 0x08;

    let mut s_os_no_seccomp = base;
    s_os_no_seccomp.os.seccomp_enabled = false;

    let mut s_crypto_malleable = base;
    s_crypto_malleable.crypto.s_canonical = false;

    let mut s_crypto_torsion = base;
    s_crypto_torsion.crypto.cofactor_clear = false;

    let mut s_tlog_underquorum = base;
    s_tlog_underquorum.tlog.q = 2;

    let mut s_tlog_dup_witness = base;
    s_tlog_dup_witness.tlog.dup = 1;

    let mut s_tlog_rollback = base;
    s_tlog_rollback.tlog.old_size = 17;

    let mut s_tlog_domain_collision = base;
    s_tlog_domain_collision.tlog.inner_tag = 0;

    let mut s_learn_missing_prereq = base;
    s_learn_missing_prereq.learning.mastered = 3;

    let mut s_learn_lapse = base;
    s_learn_lapse.learning.recalled = false;

    let mut s_teach_no_ce = base;
    s_teach_no_ce.teaching.ce_triggered = false;

    let mut s_teach_leaked = base;
    s_teach_leaked.teaching.leaked = true;

    let mut s_oss_k6_smuggle = base;
    s_oss_k6_smuggle.oss.k6_smuggled = 1;

    let mut s_oss_tcb_bloat = base;
    s_oss_tcb_bloat.oss.dual_tcb_bps = 501;

    vec![
        ParityScenario { id: "pcek-00-accept-canonical", pillar: "bundle", bundle: base, expected: true },
        ParityScenario { id: "pcek-01-reject-os-unsealed", pillar: "os", bundle: s_os_unsealed, expected: false },
        ParityScenario { id: "pcek-02-reject-os-cap-escalate", pillar: "os", bundle: s_os_cap_escalate, expected: false },
        ParityScenario { id: "pcek-03-reject-os-no-seccomp", pillar: "os", bundle: s_os_no_seccomp, expected: false },
        ParityScenario { id: "pcek-04-reject-crypto-malleable-s", pillar: "crypto", bundle: s_crypto_malleable, expected: false },
        ParityScenario { id: "pcek-05-reject-crypto-torsion-key", pillar: "crypto", bundle: s_crypto_torsion, expected: false },
        ParityScenario { id: "pcek-06-reject-tlog-underquorum", pillar: "tlog", bundle: s_tlog_underquorum, expected: false },
        ParityScenario { id: "pcek-07-reject-tlog-dup-witness", pillar: "tlog", bundle: s_tlog_dup_witness, expected: false },
        ParityScenario { id: "pcek-08-reject-tlog-rollback", pillar: "tlog", bundle: s_tlog_rollback, expected: false },
        ParityScenario { id: "pcek-09-reject-tlog-domain-collision", pillar: "tlog", bundle: s_tlog_domain_collision, expected: false },
        ParityScenario { id: "pcek-10-reject-learning-missing-prereq", pillar: "learning", bundle: s_learn_missing_prereq, expected: false },
        ParityScenario { id: "pcek-11-reject-learning-lapse", pillar: "learning", bundle: s_learn_lapse, expected: false },
        ParityScenario { id: "pcek-12-reject-teaching-no-ce", pillar: "teaching", bundle: s_teach_no_ce, expected: false },
        ParityScenario { id: "pcek-13-reject-teaching-proof-leaked", pillar: "teaching", bundle: s_teach_leaked, expected: false },
        ParityScenario { id: "pcek-14-reject-oss-k6-smuggle", pillar: "oss", bundle: s_oss_k6_smuggle, expected: false },
        ParityScenario { id: "pcek-15-reject-oss-tcb-bloat", pillar: "oss", bundle: s_oss_tcb_bloat, expected: false },
    ]
}

/// Evaluate canonical scenario `scenario_id` (0..15). Returns `Some(admitted)` or `None` if OOB.
pub fn eval_canonical_scenario(scenario_id: u32) -> Option<bool> {
    let scenarios = canonical_parity_scenarios();
    scenarios
        .get(scenario_id as usize)
        .map(|s| pcek_bundle_admit(&s.bundle))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn os_cap_attenuation_and_sandbox_gate() {
        assert_eq!(effective_cap_mask(0x0F, 0x07), 0x07);
        assert_eq!(effective_cap_mask(0xFF, 0x155), 0x55);
        assert!(os_sandbox_admit(0x0F, 0x0F, 0x07, 0x05, true, true, true, true));
        assert!(!os_sandbox_admit(0x07, 0x0F, 0x07, 0x05, true, true, true, true));
        assert!(!os_sandbox_admit(0x0F, 0x0F, 0x07, 0x08, true, true, true, true));
        assert!(!os_sandbox_admit(0x0F, 0x0F, 0x07, 0x05, false, true, true, true));
        assert!(!os_sandbox_admit(0x0F, 0x0F, 0x07, 0x05, true, true, true, false));
    }

    #[test]
    fn fsrs_stability_update_and_lapse_bounds() {
        assert_eq!(fsrs_next_stability_bps(1200, 7000, 18_000), 1849);
        assert_eq!(fsrs_next_stability_bps(1000, 8500, 20_000), 1301);
        assert_eq!(fsrs_next_stability_bps(365_000, 5000, 20_000), 365_000);
        assert_eq!(fsrs_lapse_stability_bps(1000, 3000), 300);
        assert_eq!(fsrs_lapse_stability_bps(200, 1000), 100);
    }

    #[test]
    fn oss_palomar7_gate_matches_lean_pillar_53() {
        assert!(oss_palomar7_admit(5, 0, 0, 0, 340, 20, 20, 0));
        assert!(oss_palomar7_admit(5, 0, 0, 0, 0, 1, 1, 0));
        assert!(!oss_palomar7_admit(4, 0, 0, 0, 340, 20, 20, 0));
        assert!(!oss_palomar7_admit(5, 1, 0, 0, 340, 20, 20, 0));
        assert!(!oss_palomar7_admit(5, 0, 1, 0, 340, 20, 20, 0));
        assert!(!oss_palomar7_admit(5, 0, 0, 1, 340, 20, 20, 0));
        assert!(!oss_palomar7_admit(5, 0, 0, 0, 501, 20, 20, 0));
        assert!(!oss_palomar7_admit(5, 0, 0, 0, 340, 19, 20, 0));
        assert!(!oss_palomar7_admit(5, 0, 0, 0, 340, 20, 20, 1));
    }

    #[test]
    fn teaching_credit_zero_on_gate_violation_and_clamped_on_admit() {
        assert_eq!(
            pcek_teaching_credit(true, 0x99, 1, 2, false, 1, 2, 7200, 5000, 8500, 25, 20),
            20
        );
        assert_eq!(
            pcek_teaching_credit(false, 0x99, 1, 2, false, 1, 2, 7200, 5000, 8500, 15, 20),
            0
        );
        assert_eq!(
            pcek_teaching_credit(true, 0x99, 2, 2, false, 1, 2, 7200, 5000, 8500, 15, 20),
            0
        );
        assert_eq!(
            pcek_teaching_credit(true, 0x99, 1, 2, true, 1, 2, 7200, 5000, 8500, 15, 20),
            0
        );
    }

    #[test]
    fn canonical_16_parity_scenarios_match_expected() {
        let scenarios = canonical_parity_scenarios();
        assert_eq!(scenarios.len(), 16);
        for (i, s) in scenarios.iter().enumerate() {
            assert_eq!(
                pcek_bundle_admit(&s.bundle),
                s.expected,
                "scenario {} ({}) mismatch",
                i,
                s.id
            );
        }
    }
}
