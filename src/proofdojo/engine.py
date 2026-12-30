"""ProofDojo Core Teaching, Learning & 6-Pillar Security Lab Engine (v1.1.0).

Bit-exact pure-Python executable mirror of the Pure-Init Lean 4.37.0 ProofDojo
kernel (Pedagogy/ZPD/Mastery + 15 Unified Interactive Labs across all 6 Core Mission
Pillars: OS Landlock, RFC 9591 FROST, RFC 9420 MLS TreeKEM, Linux eBPF ALU32,
BFT 3f+1 Quorum, GAR & Reflected Fenchel-Young, VeriEpoch Confidential Realm/WASI,
C2SP/PeerDAS, Anytime-Valid e-Process RLVR/Q-Matrix ZPD, VeriWorldControl Six-Pillar
Synthesis, DecentCoopProofPool Reciprocity, CertKernelMPC seL4 CDT/SPDZ/VCG,
RealCodeCvePedagogy Pillar 52, ProofCarryingExecKernel Pillar 53, and
PqcProofAttest Pillar 54 NIST FIPS 203 ML-KEM + DSSE/BFT Attestation), verified
under C3/A Diffo parity (`r = 1.0`, 0 mismatches) against Lean-emitted
`artifacts/golden_vectors.json` (210 vectors) and `artifacts/gar_fy_golden_vectors.json`
(64 vectors) -> 274 total vectors.
"""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any


@dataclass(frozen=True)
class LessonNode:
    """Ranked curriculum node; strict rank increase along prerequisites guarantees acyclicity."""

    id: int
    slug: str
    title: str
    pillar: str
    rank: int
    prereqs: tuple[int, ...]
    min_retention_bps: int = 8500


@dataclass(frozen=True)
class LearnerState:
    """Learner mastery record with FSRS-compatible retrievability in basis points [0..10000]."""

    mastered: tuple[int, ...] = ()
    retention_bps: dict[int, int] = field(default_factory=dict)


@dataclass(frozen=True)
class PartialShare:
    """FROST signer partial-share descriptor."""

    signer_id: int
    valid: bool


@dataclass(frozen=True)
class MlsCommit:
    """RFC 9420 MLS TreeKEM commit transition descriptor."""

    epoch_before: int
    epoch_after: int
    n_leaves: int
    target_node_idx: int
    parent_hash_valid: bool
    old_epoch_zeroized: bool
    fresh_leaf_entropy: bool
    single_commit_winner: bool


@dataclass(frozen=True)
class RegBounds32:
    """Abstract 32-bit Linux eBPF subregister bounds (u32_min/max, s32_min/max)."""

    u32_min: int
    u32_max: int
    s32_min: int
    s32_max: int


@dataclass(frozen=True)
class ValidatorState:
    """Concrete BFT validator participation across two competing quorums Q1 and Q2."""

    honest: bool
    in_q1: bool
    in_q2: bool


@dataclass(frozen=True)
class RealmWasiState:
    """Lab 7 (OS): Hardware Confidential Realm (ARM CCA / Intel TDX) + WASI capability state."""

    rim_matches: bool
    rem_chain_valid: bool
    debug_disabled: bool
    host_alias_count: int
    wasi_parent: int
    wasi_requested: int
    wasi_granted: int
    ambient_fd_count: int


@dataclass(frozen=True)
class C2spPeerDasState:
    """Lab 8 (Decentralized x Crypto): C2SP witness-cosigned RFC 6962 log + EIP-7594 PeerDAS."""

    witness_count: int
    byzantine_bound: int
    quorum_threshold: int
    cosig_count: int
    leaf_prefix: int
    node_prefix: int
    prev_tree_size: int
    next_tree_size: int
    consistency_valid: bool
    das_data_cols: int
    das_withheld_cols: int
    das_samples: int
    das_min_samples: int


@dataclass(frozen=True)
class RlvrEProcessState:
    """Lab 9 (Learning): Fixed-point integer anytime-valid e-process RLVR promotion state."""

    verifier_backed: bool
    mutant_killed: bool
    kernel6_clean: bool
    scale: int
    inv_alpha: int
    wealth_prev: int
    raw_e_value: int


@dataclass(frozen=True)
class TeachingZpdState:
    """Lab 9 (Teaching): Q-Matrix prerequisite-DAG + Rasch-monotone ZPD diagnostic mastery state."""

    dag_acyclic: bool
    prereq_mask: int
    mastered_mask: int
    learner_theta: int
    item_difficulty: int
    zpd_half_width: int
    mutant_repaired: bool
    answer_not_leaked: bool


@dataclass(frozen=True)
class VwcOsCapState:
    """Lab 10 (OS): Rewrite-resistant capability state with runtime rollback."""

    cap_mask: int
    max_retries: int
    denials: int
    halted: bool
    clean_root: int
    live_root: int
    dirty_caps: int


@dataclass(frozen=True)
class VwcPqPcsState:
    """Lab 10 (Cryptography): Post-Quantum Post-Compromise Security chunked ML-KEM ratchet."""

    epoch: int
    chunks_received: int
    chunks_total: int
    fresh_kem_entropy: bool
    old_slot_zeroized: bool
    dh_compromised_by_quantum: bool
    prior_state_stolen: bool
    mac_tag_ok: bool
    adv_knows_key: bool


@dataclass(frozen=True)
class VwcPqcTLogState:
    """Lab 10 (Decentralized): PQC C2SP transparency log & 2f+1 witness quorum state."""

    pqc_sig_bytes: int
    leaf_digest_bytes: int
    max_leaf_bytes: int
    old_tree_size: int
    new_tree_size: int
    prefix_consistent: bool
    validator_count: int
    max_byzantine: int
    witness_count: int
    duplicate_witnesses: int


@dataclass(frozen=True)
class VwcClsRsiState:
    """Lab 10 (Learning): CLS-RSI fast-wake non-regression & slow-sleep MDL contraction state."""

    wake_fixes: int
    wake_regressions: int
    anchor_before: int
    anchor_after: int
    mdl_before: int
    penalty_before: int
    mdl_after: int
    penalty_after: int


@dataclass(frozen=True)
class VwcTutorState:
    """Lab 10 (Teaching): Lean world-model error diagnosis & zero-leakage ZPD tutor state."""

    error_measure_before: int
    error_measure_after: int
    steps_remaining: int
    hint_level: int
    full_proof_level: int
    answer_leaked: bool


@dataclass(frozen=True)
class VwcOssC3AArtifact:
    """Lab 10 (Open Source): Reproducible C3/A artifact provenance state."""

    build_hash_a: int
    build_hash_b: int
    sorry_count: int
    custom_axiom_count: int
    native_decide_count: int
    comparator_pinned: bool


@dataclass(frozen=True)
class VeriWorldBundle:
    """Lab 10 (All 6 Core Mission Pillars): Compositional VeriWorldControl bundle."""

    os: VwcOsCapState
    allow_mask: int
    req_mask: int
    crypto: VwcPqPcsState
    msg_epoch: int
    decent: VwcPqcTLogState
    learning: VwcClsRsiState
    teaching: VwcTutorState
    oss: VwcOssC3AArtifact


@dataclass(frozen=True)
class CoopProofReceipt:
    """Lab 11 (CoopPoolReciprocity): Kernel-verified proof receipt with untrusted advisor fields."""

    task_digest: int
    verified_digest: int
    kernel_verified: bool
    axioms_clean: bool
    base_credit: int
    advisor_score: int
    advisor_hint: bool


@dataclass(frozen=True)
class CoopK6Inputs:
    """Lab 11 (TrustedClosure): Kernel #6 QED_LEAF gate inputs."""

    target_thms: int
    checked_thms: int
    missing_thms: int
    axiom_stubs: int
    incomplete_count: int
    forbidden_axioms: int
    smuggled_count: int
    beta_kernel_num: int
    beta_kernel_den: int
    beta_cap_num: int
    beta_cap_den: int


@dataclass(frozen=True)
class CoopK7State:
    """Lab 11 (CoopPoolReciprocity): Kernel #7 QED_LEAF audit state with untrusted advisor fields."""

    phase1_pre_import_passed: bool
    phase2_compiled_scanned: bool
    trust_critical_violations: int
    forbidden_axioms: int
    missing_targets: int
    advisor_verdict: bool
    advisor_confidence: int


@dataclass(frozen=True)
class CoopSuperConvergenceBundle:
    """Lab 11 (Decentralized x Learning): V400SuperConvergenceBundle mirror."""

    mem_used: int
    mem_cap: int
    host_writes: int
    landlock_ro: bool
    rcpt: CoopProofReceipt
    workers: int
    work: int
    overhead: int
    reward_pool: int
    pool_denom: int
    sybil_weights: tuple[int, ...]
    old_mastery: int
    new_mastery: int
    clt_intrinsic: int
    clt_extraneous: int
    clt_germane: int
    clt_cap: int
    peek_count: int
    k6_inputs: CoopK6Inputs
    k7_state: CoopK7State


@dataclass(frozen=True)
class CdtNode:
    """Lab 12 (CertKernelMPC): seL4 Capability Derivation Tree node."""

    id: int
    parent_id: int
    rights: int
    alive: bool


@dataclass(frozen=True)
class FrameRange:
    """Lab 12 (CertKernelMPC): Physical memory frame range [base, base + size)."""

    base: int
    size: int


@dataclass(frozen=True)
class CertMpcOsInput:
    """Lab 12 (OS): memfd_seal 0xF + seL4 CDT + FrameRange retype input."""

    mfd_allow_sealing: bool
    seal_mask: int
    payload_len: int
    max_len: int
    parent_rights: int
    mint_mask: int
    claimed_child_rights: int
    revoke_target: int
    cdt_nodes: tuple[CdtNode, ...]
    parent_frame: FrameRange
    child_frame_a: FrameRange
    child_frame_b: FrameRange


@dataclass(frozen=True)
class CertMpcCryptoInput:
    """Lab 12 (Crypto): F_{M_61} SPDZ Beaver triple + global MAC + hybrid PQ combiner."""

    a: int
    b: int
    c: int
    x: int
    y: int
    alpha: int
    opened_val: int
    opened_mac: int
    pq_valid: bool
    classical_valid: bool
    domain_bound: bool
    pq_transcript_hash: int
    classical_transcript_hash: int


@dataclass(frozen=True)
class CertMpcDecentInput:
    """Lab 12 (Decentralized): FormalEcon VCG Clarke-Pivot + bond-slashing escrow."""

    true_val: int
    alt_bid: int
    w_other_out: int
    w_other_in: int
    bond: int
    bribe: int
    p_num: int
    p_den: int


@dataclass(frozen=True)
class CveCommitReveal:
    """Lab 13 (RealCodeCvePedagogy Pillar 52): Anti-peek commit-before-reveal envelope."""

    commit_round: int
    reveal_round: int
    attempt_commit_digest: int
    expected_commit_digest: int
    pre_commit_hint_peeks: int
    mutant_killed: bool
    raw_mastery_delta: int
    max_mastery_delta: int
    clt_load: int
    clt_budget: int


@dataclass(frozen=True)
class CveDrillAttempt:
    """Lab 13 (RealCodeCvePedagogy Pillar 52): CVE diagnosis and patch attempt."""

    commit_reveal: CveCommitReveal
    sorry_count: int
    bug_class_code: int
    expected_bug_class_code: int
    pillar_patch_ok: bool


@dataclass(frozen=True)
class OuterFringeSchedule:
    """Lab 13 (RealCodeCvePedagogy Pillar 52): Doignon-Falmagne outer-fringe + conformal + Wilson ZPD."""

    prereq_mask: int
    mastered_mask: int
    target_skill_bit: int
    cal_n: int
    alpha_num: int
    alpha_den: int
    p_hat_bps: int
    p_lo_bps: int
    p_hi_bps: int
    zpd_min_bps: int
    zpd_max_bps: int


@dataclass(frozen=True)
class PcekOsSandboxState:
    """Lab 14 (Pillar 53 OS): Linux memfd_seal 0xF + 8-bit cap attenuation + NNP + seccomp-BPF."""

    seals: int
    parent_cap_mask: int
    child_cap_mask: int
    requested_cap_mask: int
    no_new_privs: bool
    seccomp_enabled: bool
    denied_syscalls_blocked: bool
    sealed_write_denied: bool


@dataclass(frozen=True)
class PcekCryptoReceiptState:
    """Lab 14 (Pillar 53 Crypto): Strict RFC 8032 Ed25519 + domain-bound SHA-256 receipt."""

    sig_len: int
    pub_key_len: int
    domain_tag_ok: bool
    s_canonical: bool
    point_on_curve: bool
    cofactor_clear: bool
    ed25519_verified: bool
    digest_matches: bool


@dataclass(frozen=True)
class PcekTLogQuorumState:
    """Lab 14 (Pillar 53 Decentralized): C2SP TLog inclusion/consistency + 3f+1/2f+1 witness quorum."""

    old_tree_size: int
    new_tree_size: int
    leaf_index: int
    total_witnesses: int
    max_byzantine: int
    signed_distinct_witnesses: int
    duplicate_witness_count: int
    consistency_proof_valid: bool
    inclusion_proof_valid: bool
    merkle_leaf_tag: int
    merkle_inner_tag: int
    all_sigs_valid: bool


@dataclass(frozen=True)
class PcekLearningMasteryState:
    """Lab 14 (Pillar 53 Learning): 16-bit prerequisite DAG + exact integer FSRS stability."""

    prereq_mask: int
    mastered_mask: int
    target_bit: int
    stab_before_bps: int
    stab_after_bps: int
    ret_bps: int
    gain_bps: int
    recalled: bool


@dataclass(frozen=True)
class PcekTeachingGateState:
    """Lab 14 (Pillar 53 Teaching): Counterexample-Before-Proof + zero-leakage ZPD teaching gate."""

    counterexample_triggered: bool
    counterexample_witness_hash: int
    counterexample_round: int
    proof_credit_round: int
    solution_leaked: bool
    hint_tier: int
    max_hint_tier: int
    learner_rate_bps: int
    zpd_min_bps: int
    zpd_max_bps: int
    raw_credit: int
    max_credit: int


@dataclass(frozen=True)
class PcekOssPalomar7State:
    """Lab 14 (Pillar 53 OSS): Palomar 7/7 + Dual-TCB (<= 5%) + 100% mutant kill + 0 external deps."""

    k1_to_5_passed: int
    k6_smuggled_count: int
    k7_init_hits: int
    k7_trust_critical_violations: int
    dual_tcb_bps: int
    mutants_caught: int
    mutants_total: int
    external_deps: int


@dataclass(frozen=True)
class PcekBundle:
    """Lab 14 (Pillar 53): Coupled 6-pillar Proof-Carrying Execution Kernel bundle."""

    os: PcekOsSandboxState
    crypto: PcekCryptoReceiptState
    tlog: PcekTLogQuorumState
    learning: PcekLearningMasteryState
    teaching: PcekTeachingGateState
    oss: PcekOssPalomar7State


@dataclass(frozen=True)
class LabDefinition:
    """Executable mission-pillar lab with clean invariant and BugInjection counterexample."""

    slug: str
    pillar: str
    title: str
    lean_module: str
    bug_id: str
    vulnerability_summary: str


# ---------------------------------------------------------------------------
# 1. Pedagogy, ZPD Frontier & Mastery Kernel (mirrors ProofDojo.Pedagogy)
# ---------------------------------------------------------------------------


def lookup_retention(retention_bps: dict[int, int], lesson_id: int) -> int:
    return int(retention_bps.get(lesson_id, 0))


def prereq_satisfied(state: LearnerState, min_ret_bps: int, prereq_id: int) -> bool:
    return (prereq_id in state.mastered) and (
        lookup_retention(state.retention_bps, prereq_id) >= min_ret_bps
    )


def in_zpd_frontier(state: LearnerState, lesson: LessonNode) -> bool:
    if lesson.id in state.mastered:
        return False
    return all(prereq_satisfied(state, lesson.min_retention_bps, pid) for pid in lesson.prereqs)


def award_mastery(proof_ok: bool, bug_caught: bool, ret_bps: int, min_ret_bps: int) -> bool:
    return bool(proof_ok and bug_caught and (ret_bps >= min_ret_bps))


def compute_zpd_frontier(
    state: LearnerState, curriculum: tuple[LessonNode, ...]
) -> list[LessonNode]:
    return [node for node in curriculum if in_zpd_frontier(state, node)]


# ---------------------------------------------------------------------------
# 2. OS Pillar — Linux Landlock LSM (mirrors ProofDojo.Labs.OsLandlock)
# ---------------------------------------------------------------------------


def restrict_self(parent: int, rule: int) -> int:
    return parent & rule


def buggy_restrict_self(parent: int, rule: int) -> int:
    """H1 BugInjection mutant: bitwise OR escalates sandbox privileges."""
    return parent | rule


def mask_subset(sub: int, sup: int) -> bool:
    return (sub & sup) == sub


def abi_mask_sanitize(requested: int, known_abi: int) -> int:
    return requested & known_abi


def rename_allowed(src_domain: int, dst_domain: int) -> bool:
    return mask_subset(dst_domain, src_domain)


def landlock_transition_safe(parent: int, rule: int, known_abi: int, dst_domain: int) -> bool:
    eff_rule = abi_mask_sanitize(rule, known_abi)
    child = restrict_self(parent, eff_rule)
    return (
        mask_subset(child, parent)
        and mask_subset(eff_rule, known_abi)
        and rename_allowed(child, dst_domain)
    )


# ---------------------------------------------------------------------------
# 3. Cryptography x Decentralized — RFC 9591 FROST (mirrors CryptoFrost)
# ---------------------------------------------------------------------------


def consume_nonce(nonce_state: str) -> str | None:
    if nonce_state == "fresh":
        return "zeroized"
    if nonce_state in ("consumed", "zeroized"):
        return None
    raise ValueError(f"Unknown nonce state: {nonce_state!r}")


def find_invalid_signer(shares: list[PartialShare]) -> int | None:
    for share in shares:
        if not share.valid:
            return share.signer_id
    return None


def all_distinct_ids(ids: list[int]) -> bool:
    return len(ids) == len(set(ids))


def frost_aggregate_safe(
    t: int, n: int, shares: list[PartialShare], binding_bound: bool, nonce_state: str
) -> bool:
    ids = [s.signer_id for s in shares]
    distinct_ok = all_distinct_ids(ids)
    shares_ok = find_invalid_signer(shares) is None
    nonce_ok = consume_nonce(nonce_state) is not None
    return (
        (1 <= t <= n)
        and (t <= len(shares))
        and distinct_ok
        and bool(binding_bound)
        and nonce_ok
        and shares_ok
    )


def buggy_frost_aggregate(
    t: int, n: int, shares: list[PartialShare], _binding_bound: bool, _nonce_state: str
) -> bool:
    """H2 BugInjection mutant: skips binding-factor and nonce-zeroization checks."""
    return (1 <= t <= n) and (t <= len(shares))


# ---------------------------------------------------------------------------
# 4. Decentralized x Cryptography — RFC 9420 MLS TreeKEM (mirrors DecentMls)
# ---------------------------------------------------------------------------


def ratchet_tree_nodes(n_leaves: int) -> int:
    return 0 if n_leaves == 0 else (2 * n_leaves - 1)


def mls_commit_safe(commit: MlsCommit) -> bool:
    return (
        (commit.n_leaves >= 1)
        and (commit.target_node_idx < ratchet_tree_nodes(commit.n_leaves))
        and (commit.epoch_after == commit.epoch_before + 1)
        and bool(commit.parent_hash_valid)
        and bool(commit.old_epoch_zeroized)
        and bool(commit.fresh_leaf_entropy)
        and bool(commit.single_commit_winner)
    )


def buggy_mls_commit_safe(commit: MlsCommit) -> bool:
    """H3 BugInjection mutant: skips parent-hash and forward-secrecy erasure checks."""
    return (
        (commit.n_leaves >= 1)
        and (commit.target_node_idx < ratchet_tree_nodes(commit.n_leaves))
        and (commit.epoch_after == commit.epoch_before + 1)
    )


# ---------------------------------------------------------------------------
# 4b. OS x Open Source — Linux eBPF ALU32 Verifier (mirrors OsEbpfAlu32)
# ---------------------------------------------------------------------------

U32_MAX_LIMIT = 4294967295
U32_SIGN_BIT = 2147483648
U32_MOD = 4294967296
S32_MIN_LIMIT = -2147483648
S32_MAX_LIMIT = 2147483647


def u32_to_s32(v: int) -> int:
    return v if v < U32_SIGN_BIT else v - U32_MOD


def alu32_add_wrap(v: int, k: int) -> int:
    s = v + k
    return s if s < U32_MOD else s - U32_MOD


def ebpf_bounds_well_formed(b: RegBounds32) -> bool:
    return (
        (0 <= b.u32_min <= b.u32_max <= U32_MAX_LIMIT)
        and (S32_MIN_LIMIT <= b.s32_min <= b.s32_max <= S32_MAX_LIMIT)
    )


def refine_signed_nonneg(b: RegBounds32) -> RegBounds32:
    return RegBounds32(
        u32_min=b.u32_min,
        u32_max=min(b.u32_max, S32_MAX_LIMIT),
        s32_min=max(b.s32_min, 0),
        s32_max=b.s32_max,
    )


def ebpf_alu32_access_safe(b: RegBounds32, add_imm: int, buf_len: int) -> bool:
    return (
        ebpf_bounds_well_formed(b)
        and (0 <= b.s32_min)
        and (b.u32_max < U32_SIGN_BIT)
        and (b.u32_max <= b.s32_max)
        and (b.u32_max + add_imm <= U32_MAX_LIMIT)
        and (b.u32_max + add_imm < buf_len)
    )


def buggy_ebpf_alu32_access_safe(b: RegBounds32, add_imm: int, buf_len: int) -> bool:
    """H4 BugInjection mutant: CVE-class ALU32 sign-extension confusion (checks only s32_max)."""
    return ebpf_bounds_well_formed(b) and (b.s32_max + add_imm < buf_len)


# ---------------------------------------------------------------------------
# 4c. Decentralized x Crypto — BFT 3f+1 Quorum Intersection (mirrors DecentBftQuorum)
# ---------------------------------------------------------------------------


def bft_quorum_safe(n: int, f: int, q1: int, q2: int) -> bool:
    return (n >= 3 * f + 1) and (q1 <= n) and (q2 <= n) and (q1 + q2 > n + f)


def buggy_bft_quorum_safe(n: int, f: int, q1: int, q2: int) -> bool:
    """H5 BugInjection mutant: sub-quorum misconception accepting q >= 2f (split-brain!)."""
    return (n >= 3 * f + 1) and (q1 <= n) and (q2 <= n) and (q1 >= 2 * f) and (q2 >= 2 * f)


def mk_subquorum_splitbrain(f: int) -> list[ValidatorState]:
    """Exact minimal n = 3f + 1, q1 = q2 = 2f split-brain roster with 0 honest overlap."""
    return (
        [ValidatorState(False, True, True) for _ in range(f)]
        + [ValidatorState(True, True, False) for _ in range(f)]
        + [ValidatorState(True, False, True) for _ in range(f)]
        + [ValidatorState(True, False, False)]
    )


def bft_roster_stats(roster: list[ValidatorState]) -> dict[str, int]:
    return {
        "n": len(roster),
        "byz": sum(1 for v in roster if not v.honest),
        "q1": sum(1 for v in roster if v.in_q1),
        "q2": sum(1 for v in roster if v.in_q2),
        "overlap": sum(1 for v in roster if v.in_q1 and v.in_q2),
        "honest_overlap": sum(1 for v in roster if v.honest and v.in_q1 and v.in_q2),
    }


# ---------------------------------------------------------------------------
# 4d. OS (Lab 7) — Confidential Realm + WASI Attenuation (mirrors OsRealmWasi)
# ---------------------------------------------------------------------------


def and_bits(d: int, a: int, b: int) -> int:
    acc = 0
    mult = 1
    x, y = a, b
    for _ in range(d):
        acc += ((x % 2) * (y % 2)) * mult
        x //= 2
        y //= 2
        mult *= 2
    return acc


def and_not_bits(d: int, a: int, b: int) -> int:
    acc = 0
    mult = 1
    x, y = a, b
    for _ in range(d):
        acc += ((x % 2) * (1 - (y % 2))) * mult
        x //= 2
        y //= 2
        mult *= 2
    return acc


def pow2_nat(n: int) -> int:
    return 1 << n


def wasi_cap_attenuate(cap_parent: int, cap_mask: int) -> int:
    return and_bits(16, cap_parent, cap_mask)


def wasi_cap_subset(child: int, parent: int) -> bool:
    return and_bits(16, child, parent) == child


def realm_wasi_admit(r: RealmWasiState) -> bool:
    return (
        bool(r.rim_matches)
        and bool(r.rem_chain_valid)
        and bool(r.debug_disabled)
        and (r.host_alias_count == 0)
        and (r.wasi_granted == wasi_cap_attenuate(r.wasi_parent, r.wasi_requested))
        and wasi_cap_subset(r.wasi_granted, r.wasi_parent)
        and (r.ambient_fd_count == 0)
    )


def buggy_realm_wasi_admit(r: RealmWasiState) -> bool:
    """H6 BugInjection mutant: omits debug_disabled and host_alias_count checks."""
    return (
        bool(r.rim_matches)
        and bool(r.rem_chain_valid)
        and (r.wasi_granted == wasi_cap_attenuate(r.wasi_parent, r.wasi_requested))
        and wasi_cap_subset(r.wasi_granted, r.wasi_parent)
        and (r.ambient_fd_count == 0)
    )


# ---------------------------------------------------------------------------
# 4e. Decentralized x Crypto (Lab 8) — C2SP Witness Quorum + EIP-7594 PeerDAS
# ---------------------------------------------------------------------------


def quorum_overlap(w1: int, w2: int, union_size: int) -> int:
    return max(0, w1 + w2 - union_size)


def peer_das_escape_bounded(escape_num: int, escape_den: int, samples: int) -> bool:
    return (escape_num * pow2_nat(samples)) <= escape_den


def c2sp_peerdas_admit(d: C2spPeerDasState) -> bool:
    return (
        (4 <= d.witness_count)
        and (d.quorum_threshold <= d.witness_count)
        and ((d.witness_count + d.byzantine_bound) < (2 * d.quorum_threshold))
        and (d.quorum_threshold <= d.cosig_count)
        and (d.cosig_count <= d.witness_count)
        and (d.leaf_prefix == 0)
        and (d.node_prefix == 1)
        and (d.prev_tree_size <= d.next_tree_size)
        and bool(d.consistency_valid)
        and (1 <= d.das_data_cols)
        and (d.das_withheld_cols <= d.das_data_cols)
        and (16 <= d.das_min_samples)
        and (d.das_min_samples <= d.das_samples)
    )


def buggy_c2sp_peerdas_admit(d: C2spPeerDasState) -> bool:
    """H7 BugInjection mutant: omits n + f < 2*t quorum intersection check (split-view!)."""
    return (
        (4 <= d.witness_count)
        and (d.quorum_threshold <= d.witness_count)
        and (d.quorum_threshold <= d.cosig_count)
        and (d.cosig_count <= d.witness_count)
        and (d.leaf_prefix == 0)
        and (d.node_prefix == 1)
        and (d.prev_tree_size <= d.next_tree_size)
        and bool(d.consistency_valid)
        and (1 <= d.das_data_cols)
        and (d.das_withheld_cols <= d.das_data_cols)
        and (16 <= d.das_min_samples)
        and (d.das_min_samples <= d.das_samples)
    )


# ---------------------------------------------------------------------------
# 4f. Learning x Teaching (Lab 9) — Anytime-Valid e-Process RLVR + Q-Matrix ZPD
# ---------------------------------------------------------------------------


def effective_e_value(l_state: RlvrEProcessState) -> int:
    if l_state.verifier_backed and l_state.mutant_killed and l_state.kernel6_clean:
        return l_state.raw_e_value
    return 0


def rlvr_wealth_next(l_state: RlvrEProcessState) -> int:
    if l_state.scale == 0:
        return 0
    return (l_state.wealth_prev * effective_e_value(l_state)) // l_state.scale


def rlvr_eprocess_admit(l_state: RlvrEProcessState) -> bool:
    return (
        bool(l_state.verifier_backed)
        and bool(l_state.mutant_killed)
        and bool(l_state.kernel6_clean)
        and (1 <= l_state.scale)
        and (20 <= l_state.inv_alpha)
        and ((l_state.scale * l_state.inv_alpha) <= rlvr_wealth_next(l_state))
    )


def missing_prereq_mask(t: TeachingZpdState) -> int:
    return and_not_bits(16, t.prereq_mask, t.mastered_mask)


def teaching_zpd_admit(t: TeachingZpdState) -> bool:
    return (
        bool(t.dag_acyclic)
        and (missing_prereq_mask(t) == 0)
        and (t.learner_theta <= (t.item_difficulty + t.zpd_half_width))
        and (t.item_difficulty <= (t.learner_theta + t.zpd_half_width))
        and bool(t.mutant_repaired)
        and bool(t.answer_not_leaked)
    )


def rlvr_zpd_mastery_admit(l_state: RlvrEProcessState, t: TeachingZpdState) -> bool:
    return rlvr_eprocess_admit(l_state) and teaching_zpd_admit(t)


def buggy_rlvr_zpd_admit(l_state: RlvrEProcessState, t: TeachingZpdState) -> bool:
    """H8 BugInjection mutant: skips mutant_killed e=0 veto (allows reward-hacked promotion!)."""
    raw_wealth = 0 if l_state.scale == 0 else ((l_state.wealth_prev * l_state.raw_e_value) // l_state.scale)
    return (
        bool(l_state.verifier_backed)
        and bool(l_state.kernel6_clean)
        and (1 <= l_state.scale)
        and (20 <= l_state.inv_alpha)
        and ((l_state.scale * l_state.inv_alpha) <= raw_wealth)
        and teaching_zpd_admit(t)
    )


# ---------------------------------------------------------------------------
# 4f. All 6 Core Mission Pillars — VeriWorldControl (Lab 10, ConstellationCore v4.0.0)
# ---------------------------------------------------------------------------


def vwc_bit_and16(a: int, b: int) -> int:
    return (a & b) & 0xFFFF


def vwc_os_safe_admit(st: VwcOsCapState, allow_mask: int, req_mask: int) -> bool:
    eff = vwc_bit_and16(st.cap_mask, allow_mask)
    return (
        (not st.halted)
        and (0 < st.max_retries)
        and (st.denials < st.max_retries)
        and (0 < st.clean_root)
        and (st.live_root == st.clean_root)
        and (st.dirty_caps == 0)
        and (vwc_bit_and16(req_mask, eff) == req_mask)
    )


def vwc_pq_pcs_transition_admit(st: VwcPqPcsState, msg_epoch: int) -> bool:
    return (
        (0 < st.chunks_total)
        and (st.chunks_received == st.chunks_total)
        and (msg_epoch == st.epoch + 1)
        and bool(st.fresh_kem_entropy)
        and bool(st.old_slot_zeroized)
        and bool(st.mac_tag_ok)
    )


def vwc_buggy_pq_pcs_incomplete(st: VwcPqPcsState, msg_epoch: int) -> bool:
    """H9 BugInjection mutant (M03): admits incomplete ML-KEM chunks (0 < received < total)."""
    return (
        (0 < st.chunks_total)
        and (0 < st.chunks_received)
        and (msg_epoch == st.epoch + 1)
        and bool(st.fresh_kem_entropy)
        and bool(st.old_slot_zeroized)
        and bool(st.mac_tag_ok)
    )


def vwc_advance_chunked_kem_ratchet(st: VwcPqPcsState, msg_epoch: int) -> VwcPqPcsState:
    if vwc_pq_pcs_transition_admit(st, msg_epoch):
        return VwcPqPcsState(
            epoch=msg_epoch,
            chunks_received=st.chunks_received,
            chunks_total=st.chunks_total,
            fresh_kem_entropy=st.fresh_kem_entropy,
            old_slot_zeroized=st.old_slot_zeroized,
            dh_compromised_by_quantum=st.dh_compromised_by_quantum,
            prior_state_stolen=False,
            mac_tag_ok=st.mac_tag_ok,
            adv_knows_key=False,
        )
    return st


def vwc_honest_quorum_overlap(n: int, f: int, q1: int, q2: int) -> int:
    return max(0, (q1 + q2) - n - f)


def vwc_pqc_tlog_admit(st: VwcPqcTLogState) -> bool:
    return (
        (2420 <= st.pqc_sig_bytes)
        and (st.leaf_digest_bytes == 32)
        and (st.leaf_digest_bytes <= st.max_leaf_bytes)
        and (0 < st.old_tree_size)
        and (st.old_tree_size <= st.new_tree_size)
        and bool(st.prefix_consistent)
        and (st.validator_count == 3 * st.max_byzantine + 1)
        and (st.duplicate_witnesses == 0)
        and (2 * st.max_byzantine + 1 <= st.witness_count)
        and (st.witness_count <= st.validator_count)
    )


def vwc_cls_rsi_fast_wake_admit(st: VwcClsRsiState) -> bool:
    return (
        (st.wake_regressions < st.wake_fixes)
        and (0 < st.anchor_before)
        and (st.anchor_before <= st.anchor_after)
    )


def vwc_cls_rsi_slow_sleep_admit(st: VwcClsRsiState) -> bool:
    return (
        ((st.mdl_after + st.penalty_after) < (st.mdl_before + st.penalty_before))
        and (0 < st.anchor_before)
        and (st.anchor_before <= st.anchor_after)
    )


def vwc_cls_rsi_dual_admit(st: VwcClsRsiState) -> bool:
    return vwc_cls_rsi_fast_wake_admit(st) and vwc_cls_rsi_slow_sleep_admit(st)


def vwc_world_model_tutor_admit(st: VwcTutorState) -> bool:
    return (
        (0 < st.steps_remaining)
        and (st.error_measure_after < st.error_measure_before)
        and (0 < st.hint_level)
        and (st.hint_level < st.full_proof_level)
        and (not st.answer_leaked)
    )


def vwc_oss_c3a_admit(art: VwcOssC3AArtifact) -> bool:
    return (
        (0 < art.build_hash_a)
        and (art.build_hash_a == art.build_hash_b)
        and (art.sorry_count == 0)
        and (art.custom_axiom_count == 0)
        and (art.native_decide_count == 0)
        and bool(art.comparator_pinned)
    )


def veriworld_control_admit(b: VeriWorldBundle) -> bool:
    return (
        vwc_os_safe_admit(b.os, b.allow_mask, b.req_mask)
        and vwc_pq_pcs_transition_admit(b.crypto, b.msg_epoch)
        and vwc_pqc_tlog_admit(b.decent)
        and vwc_cls_rsi_dual_admit(b.learning)
        and vwc_world_model_tutor_admit(b.teaching)
        and vwc_oss_c3a_admit(b.oss)
    )


def buggy_veriworld_control_admit(b: VeriWorldBundle) -> bool:
    """H9 BugInjection mutant: swaps strict PQ-PCS chunk equality for incomplete-chunk mutant."""
    return (
        vwc_os_safe_admit(b.os, b.allow_mask, b.req_mask)
        and vwc_buggy_pq_pcs_incomplete(b.crypto, b.msg_epoch)
        and vwc_pqc_tlog_admit(b.decent)
        and vwc_cls_rsi_dual_admit(b.learning)
        and vwc_world_model_tutor_admit(b.teaching)
        and vwc_oss_c3a_admit(b.oss)
    )


def canonical_veriworld_bundle() -> VeriWorldBundle:
    """Canonical compliant witness matching ConstellationCore.VeriWorldControl.canonicalBundle."""
    return VeriWorldBundle(
        os=VwcOsCapState(15, 3, 1, False, 9001, 9001, 0),
        allow_mask=7,
        req_mask=5,
        crypto=VwcPqPcsState(7, 4, 4, True, True, True, True, True, True),
        msg_epoch=8,
        decent=VwcPqcTLogState(3309, 32, 64, 128, 132, True, 7, 2, 5, 0),
        learning=VwcClsRsiState(6, 1, 50, 52, 1200, 80, 950, 40),
        teaching=VwcTutorState(5, 2, 4, 2, 5, False),
        oss=VwcOssC3AArtifact(777123, 777123, 0, 0, 0, True),
    )


# ---------------------------------------------------------------------------
# 4g. Lab 11 — Decentralized Cooperative Proof-Pool (ConstellationCore.CoopPoolReciprocity)
# ---------------------------------------------------------------------------


def coop_pool_beats_solo(k: int, work: int, overhead: int) -> bool:
    return (k >= 1) and (k * overhead < (k - 1) * work)


def coop_sybil_split_credit(reward_pool: int, denom: int, weights: tuple[int, ...] | list[int]) -> int:
    if denom == 0:
        return 0
    return sum((reward_pool * w) // denom for w in weights)


def buggy_coop_sybil_split_credit(
    reward_pool: int, denom: int, weights: tuple[int, ...] | list[int]
) -> int:
    """H10 BugInjection mutant: ceiling division lets Sybil splits amplify pro-rata credit."""
    if denom == 0:
        return 0
    return sum((reward_pool * w + denom - 1) // denom for w in weights)


def coop_receipt_admitted(rcpt: CoopProofReceipt) -> bool:
    return (
        bool(rcpt.kernel_verified)
        and bool(rcpt.axioms_clean)
        and (rcpt.task_digest == rcpt.verified_digest)
        and (0 < rcpt.base_credit)
    )


def coop_k6_eval_qed_leaf_gate(inp: CoopK6Inputs) -> bool:
    return (
        (1 <= inp.target_thms)
        and (inp.checked_thms == inp.target_thms)
        and (inp.missing_thms == 0)
        and (inp.axiom_stubs == 0)
        and (inp.incomplete_count == 0)
        and (inp.forbidden_axioms == 0)
        and (inp.smuggled_count == 0)
        and (1 <= inp.beta_kernel_den)
        and (1 <= inp.beta_cap_den)
        and (inp.beta_kernel_num * inp.beta_cap_den <= inp.beta_cap_num * inp.beta_kernel_den)
    )


def coop_decide_qed_leaf_passed(st: CoopK7State) -> bool:
    return (
        bool(st.phase1_pre_import_passed)
        and bool(st.phase2_compiled_scanned)
        and (st.trust_critical_violations == 0)
        and (st.forbidden_axioms == 0)
        and (st.missing_targets == 0)
    )


def coop_super_convergence_admit(b: CoopSuperConvergenceBundle) -> bool:
    return (
        (b.mem_used <= b.mem_cap)
        and (b.host_writes == 0)
        and bool(b.landlock_ro)
        and coop_receipt_admitted(b.rcpt)
        and coop_pool_beats_solo(b.workers, b.work, b.overhead)
        and (0 < b.pool_denom)
        and (sum(b.sybil_weights) <= b.pool_denom)
        and (b.old_mastery <= b.new_mastery)
        and ((b.clt_intrinsic + b.clt_extraneous + b.clt_germane) <= b.clt_cap)
        and (b.peek_count == 0)
        and coop_k6_eval_qed_leaf_gate(b.k6_inputs)
        and coop_decide_qed_leaf_passed(b.k7_state)
    )


def buggy_coop_super_convergence_admit(b: CoopSuperConvergenceBundle) -> bool:
    """H10/M10 BugInjection mutant: trusts untrusted advisor_hint to bypass unverified receipt."""
    buggy_rcpt = (
        (bool(b.rcpt.kernel_verified) or bool(b.rcpt.advisor_hint))
        and bool(b.rcpt.axioms_clean)
        and (b.rcpt.task_digest == b.rcpt.verified_digest)
        and (0 < b.rcpt.base_credit)
    )
    return (
        (b.mem_used <= b.mem_cap)
        and (b.host_writes == 0)
        and bool(b.landlock_ro)
        and buggy_rcpt
        and coop_pool_beats_solo(b.workers, b.work, b.overhead)
        and (0 < b.pool_denom)
        and (sum(b.sybil_weights) <= b.pool_denom)
        and (b.old_mastery <= b.new_mastery)
        and ((b.clt_intrinsic + b.clt_extraneous + b.clt_germane) <= b.clt_cap)
        and (b.peek_count == 0)
        and coop_k6_eval_qed_leaf_gate(b.k6_inputs)
        and coop_decide_qed_leaf_passed(b.k7_state)
    )


# ---------------------------------------------------------------------------
# 4h. Lab 12 — CertKernelMPC OS seL4 CDT + F_{M_61} SPDZ + VCG (ConstellationCore.CertKernelMPC)
# ---------------------------------------------------------------------------

CERT_MPC_M61 = 2305843009213693951


def cdt_mint_rights(parent_rights: int, mask: int) -> int:
    return and_bits(16, parent_rights, mask)


def cdt_rights_subset(child: int, parent: int) -> bool:
    return and_bits(16, child, parent) == child


def _cdt_find_node(nodes: tuple[CdtNode, ...], cid: int) -> CdtNode | None:
    for node in nodes:
        if node.id == cid:
            return node
    return None


def _cdt_is_ancestor(fuel: int, nodes: tuple[CdtNode, ...], anc: int, cur: int) -> bool:
    if anc == cur:
        return True
    if fuel == 0:
        return False
    node = _cdt_find_node(nodes, cur)
    if node is None or node.parent_id == node.id:
        return False
    return _cdt_is_ancestor(fuel - 1, nodes, anc, node.parent_id)


def cdt_revoke(nodes: tuple[CdtNode, ...], target_id: int) -> tuple[CdtNode, ...]:
    n_len = len(nodes)
    return tuple(
        CdtNode(n.id, n.parent_id, n.rights, False)
        if _cdt_is_ancestor(n_len, nodes, target_id, n.id)
        else n
        for n in nodes
    )


def cdt_no_dangling_aliases(nodes: tuple[CdtNode, ...], target_id: int) -> bool:
    n_len = len(nodes)
    return all(
        (not n.alive) or (not _cdt_is_ancestor(n_len, nodes, target_id, n.id)) for n in nodes
    )


def memfd_code_page_admit(allow_sealing: bool, seal_mask: int, payload_len: int, max_len: int) -> bool:
    return (
        bool(allow_sealing)
        and (and_bits(16, seal_mask, 15) == 15)
        and (0 < payload_len)
        and (payload_len <= max_len)
    )


def buggy_memfd_code_page_admit(
    allow_sealing: bool, _seal_mask: int, payload_len: int, max_len: int
) -> bool:
    """H11 BugInjection mutant: skips 0xF memfd_seal check, permitting writable code pages."""
    return bool(allow_sealing) and (0 < payload_len) and (payload_len <= max_len)


def cert_mpc_os_admit(inp: CertMpcOsInput) -> bool:
    memfd_ok = memfd_code_page_admit(
        inp.mfd_allow_sealing, inp.seal_mask, inp.payload_len, inp.max_len
    )
    mint_ok = (inp.claimed_child_rights == cdt_mint_rights(inp.parent_rights, inp.mint_mask)) and (
        cdt_rights_subset(inp.claimed_child_rights, inp.parent_rights)
    )
    revoked = cdt_revoke(inp.cdt_nodes, inp.revoke_target)
    cdt_ok = cdt_no_dangling_aliases(revoked, inp.revoke_target)
    p, a, b = inp.parent_frame, inp.child_frame_a, inp.child_frame_b
    a_within = (p.base <= a.base) and (a.base + a.size <= p.base + p.size)
    b_within = (p.base <= b.base) and (b.base + b.size <= p.base + p.size)
    disjoint = (a.base + a.size <= b.base) or (b.base + b.size <= a.base)
    return memfd_ok and mint_ok and cdt_ok and a_within and b_within and disjoint


def beaver_eval_mod(p: int, a: int, b: int, c: int, x: int, y: int) -> int:
    d = (x + (p - (a % p))) % p
    e = (y + (p - (b % p))) % p
    return (c + d * b + e * a + d * e) % p


def spdz_mac_check(p: int, alpha: int, opened_val: int, opened_mac: int) -> bool:
    return ((alpha * opened_val) % p) == (opened_mac % p)


def cert_mpc_crypto_admit(inp: CertMpcCryptoInput) -> bool:
    triple_ok = (inp.c % CERT_MPC_M61) == ((inp.a * inp.b) % CERT_MPC_M61)
    beaver_ok = beaver_eval_mod(CERT_MPC_M61, inp.a, inp.b, inp.c, inp.x, inp.y) == (
        (inp.x * inp.y) % CERT_MPC_M61
    )
    mac_ok = spdz_mac_check(CERT_MPC_M61, inp.alpha, inp.opened_val, inp.opened_mac)
    hybrid_ok = (
        bool(inp.pq_valid)
        and bool(inp.classical_valid)
        and bool(inp.domain_bound)
        and (inp.pq_transcript_hash == inp.classical_transcript_hash)
    )
    return triple_ok and beaver_ok and mac_ok and hybrid_ok


def vcg_utility_int(true_val: int, bid: int, w_other_out: int, w_other_in: int) -> int:
    ext = max(0, w_other_out - w_other_in)
    if w_other_out <= bid + w_other_in:
        return true_val - ext
    return 0


def cert_mpc_decent_admit(inp: CertMpcDecentInput) -> bool:
    ext_valid = inp.w_other_in <= inp.w_other_out
    u_true = vcg_utility_int(inp.true_val, inp.true_val, inp.w_other_out, inp.w_other_in)
    u_alt = vcg_utility_int(inp.true_val, inp.alt_bid, inp.w_other_out, inp.w_other_in)
    vcg_ok = ext_valid and (u_alt <= u_true) and (0 <= u_true)
    escrow_ok = (
        (0 < inp.p_den)
        and (0 < inp.p_num)
        and (inp.p_num <= inp.p_den)
        and (inp.bribe * inp.p_den < inp.bond * inp.p_num)
    )
    return vcg_ok and escrow_ok


def cert_mpc_cdt_admit(
    os_inp: CertMpcOsInput, cr_inp: CertMpcCryptoInput, dc_inp: CertMpcDecentInput
) -> bool:
    return cert_mpc_os_admit(os_inp) and cert_mpc_crypto_admit(cr_inp) and cert_mpc_decent_admit(dc_inp)


def buggy_cert_mpc_cdt_admit(
    os_inp: CertMpcOsInput, cr_inp: CertMpcCryptoInput, dc_inp: CertMpcDecentInput
) -> bool:
    """H11/M11 BugInjection mutant: bypasses memfd 0xF immutability seal check."""
    memfd_bug = buggy_memfd_code_page_admit(
        os_inp.mfd_allow_sealing, os_inp.seal_mask, os_inp.payload_len, os_inp.max_len
    )
    mint_ok = (
        os_inp.claimed_child_rights == cdt_mint_rights(os_inp.parent_rights, os_inp.mint_mask)
    ) and cdt_rights_subset(os_inp.claimed_child_rights, os_inp.parent_rights)
    revoked = cdt_revoke(os_inp.cdt_nodes, os_inp.revoke_target)
    cdt_ok = cdt_no_dangling_aliases(revoked, os_inp.revoke_target)
    p, a, b = os_inp.parent_frame, os_inp.child_frame_a, os_inp.child_frame_b
    retype_ok = (
        (p.base <= a.base)
        and (a.base + a.size <= p.base + p.size)
        and (p.base <= b.base)
        and (b.base + b.size <= p.base + p.size)
        and ((a.base + a.size <= b.base) or (b.base + b.size <= a.base))
    )
    return (
        memfd_bug
        and mint_ok
        and cdt_ok
        and retype_ok
        and cert_mpc_crypto_admit(cr_inp)
        and cert_mpc_decent_admit(dc_inp)
    )


# ---------------------------------------------------------------------------
# 4i. Lab 13 — Real-Code CVE Pedagogy (ConstellationCore.RealCodeCvePedagogy Pillar 52)
# ---------------------------------------------------------------------------


def cve_anti_peek_ok(a: CveDrillAttempt) -> bool:
    cr = a.commit_reveal
    return (
        (cr.commit_round < cr.reveal_round)
        and (cr.attempt_commit_digest == cr.expected_commit_digest)
        and (cr.pre_commit_hint_peeks == 0)
        and (cr.clt_load <= cr.clt_budget)
        and (a.sorry_count == 0)
        and (a.bug_class_code == a.expected_bug_class_code)
        and bool(a.pillar_patch_ok)
    )


def buggy_cve_anti_peek_allow_peek(a: CveDrillAttempt) -> bool:
    """H12 BugInjection mutant: omits pre_commit_hint_peeks == 0 check."""
    cr = a.commit_reveal
    return (
        (cr.commit_round < cr.reveal_round)
        and (cr.attempt_commit_digest == cr.expected_commit_digest)
        and (cr.clt_load <= cr.clt_budget)
        and (a.sorry_count == 0)
        and (a.bug_class_code == a.expected_bug_class_code)
        and bool(a.pillar_patch_ok)
    )


def conformal_min_covered(cal_n: int, alpha_num: int, alpha_den: int) -> int:
    if alpha_den == 0:
        return 0
    return ((max(0, alpha_den - alpha_num) * (cal_n + 1)) + max(0, alpha_den - 1)) // alpha_den


def wilson_zpd_ok(
    p_hat_bps: int, p_lo_bps: int, p_hi_bps: int, zpd_min_bps: int, zpd_max_bps: int
) -> bool:
    return (
        (p_lo_bps <= p_hat_bps <= p_hi_bps <= 10000)
        and (zpd_min_bps <= p_lo_bps)
        and (p_hi_bps <= zpd_max_bps)
    )


def outer_fringe_zpd_admit(s: OuterFringeSchedule) -> bool:
    missing = and_not_bits(16, s.prereq_mask, s.mastered_mask)
    already = and_bits(16, s.target_skill_bit, s.mastered_mask)
    return (
        (missing == 0)
        and (0 < s.target_skill_bit)
        and (already == 0)
        and (1 <= s.cal_n)
        and (1 <= s.alpha_den)
        and (s.alpha_num <= s.alpha_den)
        and (conformal_min_covered(s.cal_n, s.alpha_num, s.alpha_den) <= (s.cal_n + 1))
        and wilson_zpd_ok(s.p_hat_bps, s.p_lo_bps, s.p_hi_bps, s.zpd_min_bps, s.zpd_max_bps)
    )


def real_code_cve_session_admit(a: CveDrillAttempt, s: OuterFringeSchedule) -> bool:
    return cve_anti_peek_ok(a) and bool(a.commit_reveal.mutant_killed) and outer_fringe_zpd_admit(s)


def buggy_real_code_cve_session_admit(a: CveDrillAttempt, s: OuterFringeSchedule) -> bool:
    """H12/M12 BugInjection mutant: swaps strict anti-peek check for hint-peek-allowing gate."""
    return (
        buggy_cve_anti_peek_allow_peek(a)
        and bool(a.commit_reveal.mutant_killed)
        and outer_fringe_zpd_admit(s)
    )


def cve_iouring_cheri_ok(
    ring_entries: int, head_idx: int, tail_idx: int, cap_len: int, cap_tag: int
) -> bool:
    return (
        (1 <= ring_entries)
        and (head_idx < ring_entries)
        and (tail_idx < ring_entries)
        and (cap_tag == 1)
        and (tail_idx < cap_len)
    )


def cve_openmls_treekem_ok(
    parent_hash_ok: bool, ratchet_mono: bool, zombie_leaves: int, epoch_prev: int, epoch_next: int
) -> bool:
    return (
        bool(parent_hash_ok)
        and bool(ratchet_mono)
        and (zombie_leaves == 0)
        and (epoch_next == epoch_prev + 1)
    )


def cve_cometbft_quorum_merkle_ok(
    n: int, f: int, q1: int, q2: int, leaf_tag: int, inner_tag: int
) -> bool:
    return (
        (1 <= n)
        and (3 * f < n)
        and (2 * n < 3 * q1)
        and (q1 <= n)
        and (2 * n < 3 * q2)
        and (q2 <= n)
        and (leaf_tag == 0)
        and (inner_tag == 1)
    )


def cve_fsrs_retrievability_ok(
    t1: int,
    t2: int,
    ret1_bps: int,
    ret2_bps: int,
    stab_bps: int,
    min_stab_bps: int,
    max_stab_bps: int,
) -> bool:
    return (
        (t1 <= t2)
        and (ret2_bps <= ret1_bps <= 10000)
        and (1 <= min_stab_bps <= stab_bps <= max_stab_bps)
    )


def cve_tuf_snapshot_pin_ok(
    prev_ver: int, new_ver: int, ts_expiry: int, now_time: int, sha_pinned: bool
) -> bool:
    return bool(sha_pinned) and (prev_ver < new_ver) and (now_time < ts_expiry)


# ---------------------------------------------------------------------------
# 4j. Lab 14 — Proof-Carrying Execution Kernel (ConstellationCore Pillar 53)
# ---------------------------------------------------------------------------

PCEK_REQUIRED_SEALS = 15
PCEK_FSRS_MIN_STABILITY_BPS = 100
PCEK_FSRS_MAX_STABILITY_BPS = 365_000
PCEK_DOMAIN_TAG_BYTES = b"PCEK_V1\0"


def pcek_effective_cap_mask(parent: int, child: int) -> int:
    return and_bits(8, parent, child)


def pcek_os_sandbox_admit(s: PcekOsSandboxState) -> bool:
    eff = pcek_effective_cap_mask(s.parent_cap_mask, s.child_cap_mask)
    return (
        (and_bits(4, s.seals, PCEK_REQUIRED_SEALS) == PCEK_REQUIRED_SEALS)
        and (and_not_bits(8, s.requested_cap_mask, eff) == 0)
        and bool(s.no_new_privs)
        and bool(s.seccomp_enabled)
        and bool(s.denied_syscalls_blocked)
        and bool(s.sealed_write_denied)
    )


def pcek_domain_hash_hex(payload: bytes) -> str:
    return hashlib.sha256(PCEK_DOMAIN_TAG_BYTES + payload).hexdigest()


def pcek_crypto_receipt_admit(c: PcekCryptoReceiptState) -> bool:
    return (
        (c.sig_len == 64)
        and (c.pub_key_len == 32)
        and bool(c.domain_tag_ok)
        and bool(c.s_canonical)
        and bool(c.point_on_curve)
        and bool(c.cofactor_clear)
        and bool(c.ed25519_verified)
        and bool(c.digest_matches)
    )


def pcek_tlog_quorum_admit(t: PcekTLogQuorumState) -> bool:
    return (
        (t.old_tree_size <= t.new_tree_size)
        and (0 < t.new_tree_size)
        and (t.leaf_index < t.new_tree_size)
        and ((3 * t.max_byzantine + 1) <= t.total_witnesses)
        and ((2 * t.max_byzantine + 1) <= t.signed_distinct_witnesses)
        and (t.signed_distinct_witnesses <= t.total_witnesses)
        and (t.duplicate_witness_count == 0)
        and bool(t.consistency_proof_valid)
        and bool(t.inclusion_proof_valid)
        and (t.merkle_leaf_tag == 0)
        and (t.merkle_inner_tag == 1)
        and bool(t.all_sigs_valid)
    )


def pcek_fsrs_next_stability_bps(stab_bps: int, ret_bps: int, gain_bps: int) -> int:
    diff = max(0, 10_000 - ret_bps)
    raw = stab_bps + (stab_bps * diff * gain_bps) // 100_000_000 + 1
    return min(raw, PCEK_FSRS_MAX_STABILITY_BPS)


def pcek_fsrs_lapse_stability_bps(stab_bps: int, retain_bps: int) -> int:
    raw = (stab_bps * retain_bps) // 10_000
    return max(raw, PCEK_FSRS_MIN_STABILITY_BPS)


def pcek_learning_mastery_admit(l_st: PcekLearningMasteryState) -> bool:
    return (
        (and_not_bits(16, l_st.prereq_mask, l_st.mastered_mask) == 0)
        and (0 < l_st.target_bit)
        and (and_bits(16, l_st.target_bit, l_st.mastered_mask) == 0)
        and (PCEK_FSRS_MIN_STABILITY_BPS <= l_st.stab_before_bps <= PCEK_FSRS_MAX_STABILITY_BPS)
        and (l_st.ret_bps <= 10_000)
        and bool(l_st.recalled)
        and (
            l_st.stab_after_bps
            == pcek_fsrs_next_stability_bps(l_st.stab_before_bps, l_st.ret_bps, l_st.gain_bps)
        )
    )


def pcek_teaching_gate_admit(t: PcekTeachingGateState) -> bool:
    return (
        bool(t.counterexample_triggered)
        and (0 < t.counterexample_witness_hash)
        and (t.counterexample_round < t.proof_credit_round)
        and (not t.solution_leaked)
        and (t.hint_tier <= t.max_hint_tier)
        and (t.zpd_min_bps <= t.learner_rate_bps <= t.zpd_max_bps <= 10_000)
    )


def pcek_teaching_credit(t: PcekTeachingGateState) -> int:
    if not pcek_teaching_gate_admit(t):
        return 0
    return min(t.raw_credit, t.max_credit)


def pcek_oss_palomar7_admit(o: PcekOssPalomar7State) -> bool:
    return (
        (o.k1_to_5_passed == 5)
        and (o.k6_smuggled_count == 0)
        and (o.k7_init_hits == 0)
        and (o.k7_trust_critical_violations == 0)
        and (o.dual_tcb_bps <= 500)
        and (0 < o.mutants_total)
        and (o.mutants_caught == o.mutants_total)
        and (o.external_deps == 0)
    )


def pcek_bundle_admit(b: PcekBundle) -> bool:
    return (
        pcek_os_sandbox_admit(b.os)
        and pcek_crypto_receipt_admit(b.crypto)
        and pcek_tlog_quorum_admit(b.tlog)
        and pcek_learning_mastery_admit(b.learning)
        and pcek_teaching_gate_admit(b.teaching)
        and pcek_oss_palomar7_admit(b.oss)
    )


def buggy_pcek_bundle_drop_os_seal(b: PcekBundle) -> bool:
    """H13 BugInjection mutant: omits memfd 0xF seal bit check while keeping other gates."""
    return (
        bool(b.os.no_new_privs)
        and bool(b.os.seccomp_enabled)
        and bool(b.os.denied_syscalls_blocked)
        and bool(b.os.sealed_write_denied)
        and pcek_crypto_receipt_admit(b.crypto)
        and pcek_tlog_quorum_admit(b.tlog)
        and pcek_learning_mastery_admit(b.learning)
        and pcek_teaching_gate_admit(b.teaching)
        and pcek_oss_palomar7_admit(b.oss)
    )


def canonical_pcek_bundle() -> PcekBundle:
    """Canonical Pillar 53 witness matching ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle."""
    stab_after = pcek_fsrs_next_stability_bps(1200, 7000, 18_000)
    return PcekBundle(
        os=PcekOsSandboxState(15, 7, 5, 5, True, True, True, True),
        crypto=PcekCryptoReceiptState(64, 32, True, True, True, True, True, True),
        tlog=PcekTLogQuorumState(10, 16, 12, 4, 1, 3, 0, True, True, 0, 1, True),
        learning=PcekLearningMasteryState(7, 7, 8, 1200, stab_after, 7000, 18_000, True),
        teaching=PcekTeachingGateState(True, 104_729, 1, 2, False, 1, 3, 7200, 5000, 8500, 15, 20),
        oss=PcekOssPalomar7State(5, 0, 0, 0, 340, 20, 20, 0),
    )


# ---------------------------------------------------------------------------
# 4i. Pillar 53 Wave-94 Extensions: 8-Opcode VM, RFC 6962 Merkle, RFC 8032 Ed25519,
#     OS Triple-Jail, Palomar 8/8 & Offline Portable Mastery Receipt
# ---------------------------------------------------------------------------

PCEK_P25519 = (1 << 255) - 19
PCEK_ED25519_L = (1 << 252) + 27742317777372353535851937790883648493
PCEK_ED25519_D = 37095705934669439343138083508754565189542113879843219016388785533085940283555
PCEK_ED25519_BX = 15112221349535400772501151409588531511454012693041857206046113283949847762202
PCEK_ED25519_BY = 46316835694926478169428394003475163141307993866256225615783033603165251855960
PCEK_U64_MOD = 1 << 64
PCEK_VM_MAX_STACK = 64

PCEK_CANONICAL_PROG1: tuple[tuple[str, int], ...] = (
    ("push", 7),
    ("push", 6),
    ("mul", 0),
    ("push", 11),
    ("add", 0),
    ("dup", 0),
    ("xor", 0),
    ("push", 42),
    ("add", 0),
    ("halt", 0),
)

PCEK_CANONICAL_PROG2: tuple[tuple[str, int], ...] = (
    ("push", 100),
    ("push", 37),
    ("sub", 0),
    ("push", 3),
    ("mul", 0),
    ("push", 5),
    ("xor", 0),
    ("halt", 0),
)


def pcek_on_ed25519_curve(x: int, y: int) -> bool:
    x2 = (x * x) % PCEK_P25519
    y2 = (y * y) % PCEK_P25519
    lhs = (y2 - x2) % PCEK_P25519
    rhs = (1 + PCEK_ED25519_D * ((x2 * y2) % PCEK_P25519)) % PCEK_P25519
    return lhs == rhs


def pcek_ed25519_strict_admit(y: int, s: int) -> bool:
    return (0 <= y < PCEK_P25519) and (0 <= s < PCEK_ED25519_L)


def pcek_merkle_leaf_hash(payload: bytes) -> bytes:
    return hashlib.sha256(b"\x00" + payload).digest()


def pcek_merkle_node_hash(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(b"\x01" + left + right).digest()


def pcek_verify_merkle_inclusion(
    leaf_payload: bytes, proof: list[tuple[bool, bytes]], root: bytes
) -> bool:
    cur = pcek_merkle_leaf_hash(leaf_payload)
    for is_left, sibling in proof:
        cur = pcek_merkle_node_hash(sibling, cur) if is_left else pcek_merkle_node_hash(cur, sibling)
    return cur == root


def pcek_vm_exec_ops(
    ops: tuple[tuple[str, int], ...], fuel: int
) -> tuple[str, int, int]:
    """Deterministic 8-opcode fuel-bounded stack VM bit-exact with Lean/Rust/WASM/C11."""
    stack: list[int] = []
    pc = 0
    rem = fuel
    steps = 0
    while True:
        if rem <= 0:
            return ("OutOfFuel", 0, steps)
        rem -= 1
        if pc >= len(ops):
            return ("InvalidPc", 0, steps)
        op, imm = ops[pc]
        if op == "push":
            if len(stack) >= PCEK_VM_MAX_STACK:
                return ("StackOverflow", 0, steps)
            stack.append(imm % PCEK_U64_MOD)
        elif op == "add":
            if len(stack) < 2:
                return ("StackUnderflow", 0, steps)
            b = stack.pop()
            a = stack.pop()
            stack.append((a + b) % PCEK_U64_MOD)
        elif op == "sub":
            if len(stack) < 2:
                return ("StackUnderflow", 0, steps)
            b = stack.pop()
            a = stack.pop()
            stack.append((a - b) % PCEK_U64_MOD)
        elif op == "mul":
            if len(stack) < 2:
                return ("StackUnderflow", 0, steps)
            b = stack.pop()
            a = stack.pop()
            stack.append((a * b) % PCEK_U64_MOD)
        elif op == "xor":
            if len(stack) < 2:
                return ("StackUnderflow", 0, steps)
            b = stack.pop()
            a = stack.pop()
            stack.append((a % PCEK_U64_MOD) ^ (b % PCEK_U64_MOD))
        elif op == "dup":
            if len(stack) < 1:
                return ("StackUnderflow", 0, steps)
            if len(stack) >= PCEK_VM_MAX_STACK:
                return ("StackOverflow", 0, steps)
            stack.append(stack[-1])
        elif op == "swap":
            if len(stack) < 2:
                return ("StackUnderflow", 0, steps)
            stack[-1], stack[-2] = stack[-2], stack[-1]
        elif op == "halt":
            if len(stack) < 1:
                return ("StackUnderflow", 0, steps)
            return ("Ok", stack[-1], steps + 1)
        else:
            return ("InvalidOpcode", 0, steps)
        pc += 1
        steps += 1


def pcek_os_triple_jail_admit(
    base: PcekOsSandboxState, landlock_fs_restricted: bool, sealed_code_mmap_read_only: bool
) -> bool:
    return (
        pcek_os_sandbox_admit(base)
        and bool(landlock_fs_restricted)
        and bool(sealed_code_mmap_read_only)
    )


def pcek_oss_palomar8_admit(
    base: PcekOssPalomar7State, k8_refuto_vacuity_count: int
) -> bool:
    return pcek_oss_palomar7_admit(base) and (k8_refuto_vacuity_count == 0)


MASTERY_RECEIPT_SCHEMA = "proofdojo_mastery_receipt.v1"
MASTERY_DOMAIN_TAG = b"\x03"
MASTERY_DOMAIN_PREFIX = b"PCEK_MASTERY_V1\0"


def _is_valid_learner_id(learner_id: Any) -> bool:
    if not isinstance(learner_id, str) or not (1 <= len(learner_id) <= 64):
        return False
    return all((0x21 <= ord(ch) <= 0x7E) and ch not in ('|', '"', '\\') for ch in learner_id)


def _is_valid_lower_hex(val: Any, length: int) -> bool:
    return (
        isinstance(val, str)
        and len(val) == length
        and all(ch in "0123456789abcdef" for ch in val)
    )


def _compute_mastery_commitments(
    learner_id: str,
    completed_labs_mask: int,
    counterexample_witness_hash: int,
    fsrs_stability_bps: int,
    wasm_sha256_prefix: str,
    k8_traps_caught: int,
) -> tuple[str, str]:
    payload = (
        f"proofdojo_mastery_v1|{learner_id}|{completed_labs_mask}|"
        f"{counterexample_witness_hash}|{fsrs_stability_bps}|"
        f"{wasm_sha256_prefix}|{k8_traps_caught}"
    ).encode()
    receipt_digest = hashlib.sha256(MASTERY_DOMAIN_TAG + MASTERY_DOMAIN_PREFIX + payload).digest()
    merkle_leaf = hashlib.sha256(b"\x00" + receipt_digest).digest()
    return receipt_digest.hex(), merkle_leaf.hex()


def generate_mastery_receipt(
    learner_id: str,
    completed_labs_mask: int,
    counterexample_witness_hash: int,
    fsrs_stability_bps: int,
    wasm_sha256_prefix: str,
    k8_traps_caught: int,
) -> dict[str, Any]:
    """Generate a portable mastery receipt bit-exact with `pcek_core::mastery` and `.wasm`."""
    if not _is_valid_learner_id(learner_id):
        raise ValueError("Invalid learner_id")
    if not (1 <= completed_labs_mask <= 0x3FFF):
        raise ValueError("completed_labs_mask out of 14-bit range [1..0x3FFF]")
    if counterexample_witness_hash <= 0:
        raise ValueError("counterexample_witness_hash must be > 0")
    if not (100 <= fsrs_stability_bps <= 365_000):
        raise ValueError("fsrs_stability_bps out of range [100..365000]")
    if not _is_valid_lower_hex(wasm_sha256_prefix, 16):
        raise ValueError("wasm_sha256_prefix must be 16 lowercase hex chars")
    if not (0 <= k8_traps_caught <= 7):
        raise ValueError("k8_traps_caught out of 3-bit range [0..7]")

    receipt_sha256, merkle_leaf_sha256 = _compute_mastery_commitments(
        learner_id,
        completed_labs_mask,
        counterexample_witness_hash,
        fsrs_stability_bps,
        wasm_sha256_prefix,
        k8_traps_caught,
    )
    return {
        "schema": MASTERY_RECEIPT_SCHEMA,
        "learner_id": learner_id,
        "completed_labs_mask": completed_labs_mask,
        "counterexample_witness_hash": counterexample_witness_hash,
        "fsrs_stability_bps": fsrs_stability_bps,
        "wasm_sha256_prefix": wasm_sha256_prefix,
        "k8_traps_caught": k8_traps_caught,
        "domain_tag_hex": "0x03",
        "receipt_sha256": receipt_sha256,
        "merkle_leaf_sha256": merkle_leaf_sha256,
    }


def verify_mastery_receipt(receipt: dict[str, Any]) -> dict[str, Any]:
    """Verify an offline portable mastery receipt bit-exact with `pcek_core::mastery` and `.wasm`."""
    expected_keys = {
        "schema",
        "learner_id",
        "completed_labs_mask",
        "counterexample_witness_hash",
        "fsrs_stability_bps",
        "wasm_sha256_prefix",
        "k8_traps_caught",
        "domain_tag_hex",
        "receipt_sha256",
        "merkle_leaf_sha256",
    }
    errors: list[str] = []
    if not isinstance(receipt, dict):
        return {"valid": False, "errors": ["Receipt must be a JSON object"]}
    missing = sorted(expected_keys - set(receipt.keys()))
    extra = sorted(set(receipt.keys()) - expected_keys)
    if missing:
        errors.append(f"Missing fields: {missing}")
    if extra:
        errors.append(f"Unexpected fields: {extra}")
    if errors:
        return {"valid": False, "errors": errors}

    if receipt["schema"] != MASTERY_RECEIPT_SCHEMA:
        errors.append(f"Invalid schema: {receipt['schema']!r}")
    if receipt["domain_tag_hex"] != "0x03":
        errors.append(f"Invalid domain_tag_hex: {receipt['domain_tag_hex']!r}")
    if not _is_valid_learner_id(receipt["learner_id"]):
        errors.append("Invalid learner_id")

    def _check_int(field: str, lo: int, hi: int) -> int | None:
        v = receipt[field]
        if isinstance(v, bool) or not isinstance(v, int) or not (lo <= v <= hi):
            errors.append(f"Invalid {field}: {v!r}")
            return None
        return v

    labs_mask = _check_int("completed_labs_mask", 1, 0x3FFF)
    ce_hash = _check_int("counterexample_witness_hash", 1, 0xFFFF_FFFF)
    fsrs_bps = _check_int("fsrs_stability_bps", 100, 365_000)
    k8_traps = _check_int("k8_traps_caught", 0, 7)

    if not _is_valid_lower_hex(receipt["wasm_sha256_prefix"], 16):
        errors.append("Invalid wasm_sha256_prefix")
    if not _is_valid_lower_hex(receipt["receipt_sha256"], 64):
        errors.append("Invalid receipt_sha256 format")
    if not _is_valid_lower_hex(receipt["merkle_leaf_sha256"], 64):
        errors.append("Invalid merkle_leaf_sha256 format")

    if errors or labs_mask is None or ce_hash is None or fsrs_bps is None or k8_traps is None:
        return {"valid": False, "errors": errors}

    exp_rcpt, exp_leaf = _compute_mastery_commitments(
        str(receipt["learner_id"]),
        labs_mask,
        ce_hash,
        fsrs_bps,
        str(receipt["wasm_sha256_prefix"]),
        k8_traps,
    )
    if receipt["receipt_sha256"] != exp_rcpt:
        errors.append("receipt_sha256 mismatch (tampered payload or digest)")
    if receipt["merkle_leaf_sha256"] != exp_leaf:
        errors.append("merkle_leaf_sha256 mismatch (tampered RFC 6962 leaf commitment)")

    return {
        "valid": len(errors) == 0,
        "schema": receipt["schema"],
        "learner_id": receipt["learner_id"],
        "completed_labs_mask": labs_mask,
        "completed_labs_count": labs_mask.bit_count(),
        "k8_traps_caught": k8_traps,
        "fsrs_stability_bps": fsrs_bps,
        "wasm_sha256_prefix": receipt["wasm_sha256_prefix"],
        "receipt_sha256": receipt["receipt_sha256"],
        "merkle_leaf_sha256": receipt["merkle_leaf_sha256"],
        "errors": errors,
    }


# ---------------------------------------------------------------------------
# 5. Canonical 6-Pillar Curriculum & Live Exploit Lab Registry
# ---------------------------------------------------------------------------

CURRICULUM_DAG: tuple[LessonNode, ...] = (
    LessonNode(
        id=1,
        slug="foundations-proof-kernel",
        title="Pure-Init Proof Kernels & Non-Vacuity",
        pillar="Teaching & Open Source",
        rank=0,
        prereqs=(),
        min_retention_bps=8500,
    ),
    LessonNode(
        id=2,
        slug="os-landlock",
        title="Linux Landlock LSM Capability Monotonicity",
        pillar="OS",
        rank=1,
        prereqs=(1,),
        min_retention_bps=8500,
    ),
    LessonNode(
        id=3,
        slug="crypto-frost",
        title="RFC 9591 FROST Threshold Schnorr & Nonce Zeroization",
        pillar="Cryptography & Decentralized",
        rank=1,
        prereqs=(1,),
        min_retention_bps=8500,
    ),
    LessonNode(
        id=4,
        slug="decent-mls",
        title="RFC 9420 MLS TreeKEM Parent-Hash, FS & PCS",
        pillar="Decentralized & Cryptography",
        rank=2,
        prereqs=(2, 3),
        min_retention_bps=8500,
    ),
    LessonNode(
        id=5,
        slug="os-ebpf-alu32",
        title="Linux eBPF Verifier ALU32 Subregister Bounds & Sign-Wrap Safety",
        pillar="OS & Open Source",
        rank=2,
        prereqs=(2,),
        min_retention_bps=8500,
    ),
    LessonNode(
        id=6,
        slug="decent-bft-quorum",
        title="Byzantine Fault-Tolerant 3f+1 Quorum Intersection & Split-Brain Prevention",
        pillar="Decentralized & Cryptography",
        rank=2,
        prereqs=(3,),
        min_retention_bps=8500,
    ),
    LessonNode(
        id=7,
        slug="os-realm-wasi",
        title="Hardware Confidential Realm Attestation & WASI 16-Bit Capability Attenuation",
        pillar="OS",
        rank=3,
        prereqs=(5,),
        min_retention_bps=8500,
    ),
    LessonNode(
        id=8,
        slug="decent-c2sp-peerdas",
        title="C2SP Witness Quorum Anti-Split-View, RFC 6962 & EIP-7594 PeerDAS Sampling",
        pillar="Decentralized & Cryptography",
        rank=3,
        prereqs=(6,),
        min_retention_bps=8500,
    ),
    LessonNode(
        id=9,
        slug="learning-rlvr-zpd",
        title="Anytime-Valid e-Process RLVR Ville Stopping & Q-Matrix Rasch ZPD Diagnostics",
        pillar="Learning & Teaching",
        rank=3,
        prereqs=(4, 6),
        min_retention_bps=8500,
    ),
    LessonNode(
        id=10,
        slug="gar-reflected-fy",
        title="GAR Adversarial Proof Curriculum & Reflected Fenchel-Young Conformal Calibration",
        pillar="Learning, Teaching & Open Source",
        rank=3,
        prereqs=(1, 4),
        min_retention_bps=8500,
    ),
    LessonNode(
        id=11,
        slug="veriworld-control",
        title="VeriWorldControl Six-Pillar World-Model Control & Kernel #6 Synthesis",
        pillar="All 6 Core Mission Pillars",
        rank=4,
        prereqs=(7, 8, 9, 10),
        min_retention_bps=8500,
    ),
    LessonNode(
        id=12,
        slug="decent-coop-pool",
        title="Decentralized Cooperative Proof-Pool Reciprocity & Sybil Non-Amplification",
        pillar="Decentralized & Learning",
        rank=4,
        prereqs=(8, 9),
        min_retention_bps=8500,
    ),
    LessonNode(
        id=13,
        slug="cert-mpc-cdt",
        title="CertKernelMPC: seL4 CDT, memfd 0xF, F_{M_61} SPDZ & VCG Escrow",
        pillar="OS, Cryptography & Decentralized",
        rank=4,
        prereqs=(7, 8),
        min_retention_bps=8500,
    ),
    LessonNode(
        id=14,
        slug="real-code-cve",
        title="Real-Code CVE Pedagogy: Pillar 52 Anti-Peek, Outer-Fringe & 5 Real-Code Pillars",
        pillar="All 6 Core Mission Pillars",
        rank=5,
        prereqs=(11, 12, 13),
        min_retention_bps=8500,
    ),
    LessonNode(
        id=15,
        slug="proof-carrying-exec-kernel",
        title="Proof-Carrying Execution Kernel: Pillar 53 memfd_seal, Ed25519, C2SP TLog, FSRS & WASM",
        pillar="All 6 Core Mission Pillars",
        rank=6,
        prereqs=(14,),
        min_retention_bps=8500,
    ),
    LessonNode(
        id=16,
        slug="pqc-proof-attest",
        title="Post-Quantum Proof-Carrying Attestation: Pillar 54 NIST FIPS 203 ML-KEM, Zero-Div ELF & BFT DSSE",
        pillar="All 6 Core Mission Pillars",
        rank=7,
        prereqs=(15,),
        min_retention_bps=8500,
    ),
)

LAB_REGISTRY: dict[str, LabDefinition] = {
    "os-landlock": LabDefinition(
        slug="os-landlock",
        pillar="OS",
        title="Linux Landlock LSM Hierarchical Capability Sandbox",
        lean_module="ProofDojo.Labs.OsLandlockLab",
        bug_id="H1",
        vulnerability_summary=(
            "Combining parent and child Landlock masks via bitwise OR instead of AND "
            "escalates a read-only sandbox (mask=1) to read+write (mask=3)."
        ),
    ),
    "crypto-frost": LabDefinition(
        slug="crypto-frost",
        pillar="Cryptography x Decentralized",
        title="RFC 9591 FROST Threshold Schnorr Signatures",
        lean_module="ProofDojo.Labs.CryptoFrostLab",
        bug_id="H2",
        vulnerability_summary=(
            "Omitting binding-factor verification and allowing replay of a consumed signing "
            "nonce admits parallel-session Wagner forgery and immediate secret-key recovery."
        ),
    ),
    "decent-mls": LabDefinition(
        slug="decent-mls",
        pillar="Decentralized x Cryptography",
        title="RFC 9420 MLS TreeKEM Asynchronous Group Crypto",
        lean_module="ProofDojo.Labs.DecentMlsTreeKemLab",
        bug_id="H3",
        vulnerability_summary=(
            "Accepting an MLS UpdatePath commit without parent-hash verification and prior "
            "epoch-key erasure breaks both Forward Secrecy (FS) and tree integrity."
        ),
    ),
    "os-ebpf-alu32": LabDefinition(
        slug="os-ebpf-alu32",
        pillar="OS x Open Source x Teaching",
        title="Linux eBPF Verifier 32-Bit Subregister ALU32 Bounds Refinement",
        lean_module="ProofDojo.Labs.OsEbpfAlu32Lab",
        bug_id="H4",
        vulnerability_summary=(
            "CVE-class ALU32 sign-extension confusion: verifying only s32_max < buf_len "
            "admits v = 0xFFFFFFFF (s32 = -1 < 64) for massive unsigned OOB memory access."
        ),
    ),
    "decent-bft-quorum": LabDefinition(
        slug="decent-bft-quorum",
        pillar="Decentralized x Cryptography x Teaching",
        title="Byzantine Fault-Tolerant n >= 3f+1 Quorum Intersection",
        lean_module="ProofDojo.Labs.DecentBftQuorumLab",
        bug_id="H5",
        vulnerability_summary=(
            "Accepting sub-quorums of size q = 2f (e.g. n=4, f=1, q1=q2=2) leaves 0 honest "
            "validators in Q1 intersect Q2, letting f Byzantine equivocators cause split-brain."
        ),
    ),
    "os-realm-wasi": LabDefinition(
        slug="os-realm-wasi",
        pillar="OS",
        title="Hardware Confidential Realm Attestation & WASI Capability Attenuation (Lab 7)",
        lean_module="ProofDojo.Labs.OsRealmWasiLab",
        bug_id="H6",
        vulnerability_summary=(
            "Omitting hardware debugDisabled and hostAliasCount==0 checks admits a debug-enabled "
            "or host-aliased Confidential Realm even when RIM/REM and WASI attenuation pass."
        ),
    ),
    "decent-c2sp-peerdas": LabDefinition(
        slug="decent-c2sp-peerdas",
        pillar="Cryptography x Decentralized",
        title="C2SP Witness Quorum Transparency Log & EIP-7594 PeerDAS (Lab 8)",
        lean_module="ProofDojo.Labs.DecentC2spPeerDasLab",
        bug_id="H7",
        vulnerability_summary=(
            "Dropping the witness quorum intersection check n + f < 2t admits under-quorums "
            "(n=4, f=1, t=2) where two checkpoints share <= f witnesses and split-view undetected."
        ),
    ),
    "learning-rlvr-zpd": LabDefinition(
        slug="learning-rlvr-zpd",
        pillar="Learning x Teaching",
        title="Anytime-Valid e-Process RLVR & Q-Matrix Rasch ZPD Diagnostics (Lab 9)",
        lean_module="ProofDojo.Labs.LearningRlvrZpdLab",
        bug_id="H8",
        vulnerability_summary=(
            "Bypassing the unkilled-mutant e = 0 veto admits reward-hacked RLVR policies without "
            "killing live BugInjection mutants, undermining Ville optional-stopping guarantees."
        ),
    ),
    "gar-reflected-fy": LabDefinition(
        slug="gar-reflected-fy",
        pillar="Learning x Teaching x Open Source",
        title="GAR Curriculum & Reflected Fenchel-Young Conformal Calibration (Lab 6)",
        lean_module="ProofDojo.Proofs.GarReflectedFyProofs",
        bug_id="M01-M04",
        vulnerability_summary=(
            "Crediting sorryDetected rollouts, dropping reward clamps, omitting the reflected FY "
            "term, or using n instead of n+1 in split-conformal coverage breaks soundness."
        ),
    ),
    "veriworld-control": LabDefinition(
        slug="veriworld-control",
        pillar="OS x Crypto x Decentralized x Learning x Teaching x Open Source",
        title="VeriWorldControl Six-Pillar Synthesis & Kernel #6 Closure (Lab 10)",
        lean_module="ProofDojo.Labs.VeriWorldControlLab",
        bug_id="H9",
        vulnerability_summary=(
            "Accepting incomplete chunked ML-KEM handshakes (chunksReceived < chunksTotal) "
            "or ablating any of the 6 core mission pillars breaches post-quantum healing and safety."
        ),
    ),
    "decent-coop-pool": LabDefinition(
        slug="decent-coop-pool",
        pillar="Decentralized x Learning x Open Source",
        title="Decentralized Cooperative Proof-Pool Reciprocity & Sybil Invariance (Lab 11)",
        lean_module="ProofDojo.Labs.DecentCoopProofPoolLab",
        bug_id="H10",
        vulnerability_summary=(
            "Ceiling-division Sybil allocation lets split peer identities mint 6 > 5 credit, "
            "and trusting advisorHint bypasses deterministic kernel-verified receipt admission."
        ),
    ),
    "cert-mpc-cdt": LabDefinition(
        slug="cert-mpc-cdt",
        pillar="OS x Cryptography x Decentralized",
        title="CertKernelMPC: seL4 CDT, memfd_seal 0xF, F_{M_61} SPDZ & VCG Escrow (Lab 12)",
        lean_module="ProofDojo.Labs.CertMpcCdtLab",
        bug_id="H11",
        vulnerability_summary=(
            "Skipping 0xF memfd_seal immutability (sealMask=7) admits writable code pages, "
            "and skipping SPDZ global-MAC verification lets forged F_{M_61} openings slip through."
        ),
    ),
    "real-code-cve": LabDefinition(
        slug="real-code-cve",
        pillar="All 6 Core Mission Pillars (Pillar 52)",
        title="Real-Code CVE Pedagogy: Anti-Peek, Outer-Fringe Conformal ZPD & 5 Pillars (Lab 13)",
        lean_module="ProofDojo.Labs.RealCodeCvePedagogyLab",
        bug_id="H12",
        vulnerability_summary=(
            "Omitting preCommitHintPeeks == 0 awards mastery credit after peeking hints before "
            "commit, breaking Doignon-Falmagne outer-fringe & split-conformal calibration."
        ),
    ),
    "proof-carrying-exec-kernel": LabDefinition(
        slug="proof-carrying-exec-kernel",
        pillar="All 6 Core Mission Pillars (Pillar 53)",
        title="Proof-Carrying Execution Kernel: memfd_seal, Ed25519, C2SP TLog, FSRS & WASM (Lab 14)",
        lean_module="ProofDojo.Labs.ProofCarryingExecKernelLab",
        bug_id="H13",
        vulnerability_summary=(
            "Dropping F_SEAL_WRITE (seals=7), skipping RFC 8032 Ed25519 S<L canonicality, "
            "allowing duplicate C2SP witnesses, skipping FSRS prerequisites, or bypassing "
            "Counterexample-Before-Proof unlocks breaks 6-pillar execution-kernel integrity."
        ),
    ),
    "pqc-proof-attest": LabDefinition(
        slug="pqc-proof-attest",
        pillar="All 6 Core Mission Pillars (Pillar 54)",
        title="NIST FIPS 203 ML-KEM & Proof-Carrying DSSE/BFT Attestation (Lab 15)",
        lean_module="ProofDojo.Labs.PqcProofAttestLab",
        bug_id="H14",
        vulnerability_summary=(
            "Dropping the zero hardware div/idiv KyberSlash gate (elf_div_instructions > 0), "
            "perturbing d=10 Barrett bias 1665->1664 at x=2079, accepting non-canonical FIPS 203 "
            "ek coefficients >= 3329, or allowing BFT under-quorums breaches post-quantum admission."
        ),
    ),
}

LAB_ALIASES: dict[str, str] = {
    "pcek": "proof-carrying-exec-kernel",
    "mlkem": "pqc-proof-attest",
}


PQC_MLKEM_Q = 3329


@dataclass(frozen=True)
class PqcAttestAdmissionState:
    """Lab 15 (Pillar 54): DSSE + RFC 6962 + BFT + KyberSlash zero-div + Landlock admission."""

    subjects_digest_ok: bool
    dsse_ed25519_ok: bool
    rfc6962_merkle_ok: bool
    max_byzantine: int
    total_witnesses: int
    valid_distinct_signers: int
    duplicate_signers: int
    palomar8_passed: bool
    k8_refuto_vacuous: int
    elf_div_instructions: int
    landlock_abi: int
    memfd_sealed_write_eperm: bool


@dataclass(frozen=True)
class PqcSocraticAttempt:
    """Lab 15 (Pillar 54): Anti-peek Socratic mastery attempt."""

    committed_before_reveal: bool
    peeked_before_commit: bool
    answer_correct: bool
    prereqs_mastered: bool


@dataclass(frozen=True)
class PqcAttestMasterBundle:
    """Lab 15 (Pillar 54): Coupled ML-KEM + proof-carrying admission + Socratic bundle."""

    attest: PqcAttestAdmissionState
    ek_coeffs: tuple[int, ...]
    socratic: PqcSocraticAttempt


def pqc_compress_barrett_d10(x: int, bias: int = 1665) -> int:
    """NIST FIPS 203 d=10 constant-time Barrett compression (exact for bias=1665)."""
    return (((x * 1024 + bias) * 1290167) >> 32) & 1023


def pqc_ek_all_canonical(ek_coeffs: tuple[int, ...]) -> bool:
    """FIPS 203 §7.2 canonical encapsulation-key coefficient check (< 3329)."""
    return all(0 <= c < PQC_MLKEM_Q for c in ek_coeffs)


def pqc_socratic_credit(att: PqcSocraticAttempt) -> bool:
    """Anti-peek Socratic credit gate."""
    return (
        att.committed_before_reveal
        and (not att.peeked_before_commit)
        and att.answer_correct
        and att.prereqs_mastered
    )


def pqc_attest_admit(s: PqcAttestAdmissionState) -> bool:
    """Mirror of ConstellationCore.ProofCarryingPqcAttest.pqcAttestAdmit."""
    return (
        s.subjects_digest_ok
        and s.dsse_ed25519_ok
        and s.rfc6962_merkle_ok
        and (3 * s.max_byzantine + 1 <= s.total_witnesses)
        and (s.total_witnesses <= s.valid_distinct_signers + s.max_byzantine)
        and (s.duplicate_signers == 0)
        and s.palomar8_passed
        and (s.k8_refuto_vacuous == 0)
        and (s.elf_div_instructions == 0)
        and (1 <= s.landlock_abi)
        and s.memfd_sealed_write_eperm
    )


def pqc_master_bundle_admit(b: PqcAttestMasterBundle) -> bool:
    """Mirror of ConstellationCore.ProofCarryingPqcAttest.pqcMasterBundleAdmit."""
    return (
        pqc_attest_admit(b.attest)
        and pqc_ek_all_canonical(b.ek_coeffs)
        and pqc_socratic_credit(b.socratic)
    )


def buggy_pqc_bundle_drop_zero_div(b: PqcAttestMasterBundle) -> bool:
    """BugInjection H14 mutant: omits elf_div_instructions == 0 KyberSlash check."""
    s = b.attest
    return (
        s.subjects_digest_ok
        and s.dsse_ed25519_ok
        and s.rfc6962_merkle_ok
        and (3 * s.max_byzantine + 1 <= s.total_witnesses)
        and (s.total_witnesses <= s.valid_distinct_signers + s.max_byzantine)
        and (s.duplicate_signers == 0)
        and s.palomar8_passed
        and (s.k8_refuto_vacuous == 0)
        and (1 <= s.landlock_abi)
        and s.memfd_sealed_write_eperm
        and pqc_ek_all_canonical(b.ek_coeffs)
        and pqc_socratic_credit(b.socratic)
    )


def canonical_pqc_master_bundle() -> PqcAttestMasterBundle:
    """Mirror of ConstellationCore.ProofCarryingPqcAttest.canonicalPqcMasterBundle."""
    return PqcAttestMasterBundle(
        attest=PqcAttestAdmissionState(
            subjects_digest_ok=True,
            dsse_ed25519_ok=True,
            rfc6962_merkle_ok=True,
            max_byzantine=1,
            total_witnesses=4,
            valid_distinct_signers=3,
            duplicate_signers=0,
            palomar8_passed=True,
            k8_refuto_vacuous=0,
            elf_div_instructions=0,
            landlock_abi=7,
            memfd_sealed_write_eperm=True,
        ),
        ek_coeffs=(0, 17, 1664, 3328),
        socratic=PqcSocraticAttempt(
            committed_before_reveal=True,
            peeked_before_commit=False,
            answer_correct=True,
            prereqs_mastered=True,
        ),
    )


def run_lab_exploit_demo(slug: str) -> dict[str, Any]:
    """Execute the verified BugInjection witness side-by-side against the clean kernel."""
    if slug == "os-landlock":
        parent, rule = 1, 3
        clean_child = restrict_self(parent, rule)
        buggy_child = buggy_restrict_self(parent, rule)
        return {
            "lab": slug,
            "bug_id": "H1",
            "witness": {"parent_mask": parent, "rule_mask": rule},
            "clean_child_mask": clean_child,
            "buggy_child_mask": buggy_child,
            "clean_no_escalation": mask_subset(clean_child, parent),
            "buggy_no_escalation": mask_subset(buggy_child, parent),
            "bug_caught": mask_subset(clean_child, parent)
            and (not mask_subset(buggy_child, parent)),
        }
    if slug == "crypto-frost":
        shares = [PartialShare(1, True), PartialShare(2, True)]
        clean_accept = frost_aggregate_safe(2, 3, shares, False, "consumed")
        buggy_accept = buggy_frost_aggregate(2, 3, shares, False, "consumed")
        return {
            "lab": slug,
            "bug_id": "H2",
            "witness": {"t": 2, "n": 3, "binding_bound": False, "nonce_state": "consumed"},
            "clean_accepts_exploit": clean_accept,
            "buggy_accepts_exploit": buggy_accept,
            "bug_caught": (not clean_accept) and buggy_accept,
        }
    if slug == "decent-mls":
        commit = MlsCommit(7, 8, 4, 3, False, False, True, True)
        clean_accept = mls_commit_safe(commit)
        buggy_accept = buggy_mls_commit_safe(commit)
        return {
            "lab": slug,
            "bug_id": "H3",
            "witness": {
                "epoch": "7->8",
                "n_leaves": 4,
                "parent_hash_valid": False,
                "old_epoch_zeroized": False,
            },
            "clean_accepts_exploit": clean_accept,
            "buggy_accepts_exploit": buggy_accept,
            "bug_caught": (not clean_accept) and buggy_accept,
        }
    if slug == "os-ebpf-alu32":
        bounds = RegBounds32(U32_MAX_LIMIT, U32_MAX_LIMIT, -1, -1)
        clean_accept = ebpf_alu32_access_safe(bounds, 0, 64)
        buggy_accept = buggy_ebpf_alu32_access_safe(bounds, 0, 64)
        return {
            "lab": slug,
            "bug_id": "H4",
            "witness": {
                "u32_min": bounds.u32_min,
                "u32_max": bounds.u32_max,
                "s32_min": bounds.s32_min,
                "s32_max": bounds.s32_max,
                "concrete_v": U32_MAX_LIMIT,
                "u32_to_s32_v": u32_to_s32(U32_MAX_LIMIT),
                "add_imm": 0,
                "buf_len": 64,
            },
            "clean_accepts_exploit": clean_accept,
            "buggy_accepts_exploit": buggy_accept,
            "bug_caught": (not clean_accept) and buggy_accept,
        }
    if slug == "decent-bft-quorum":
        roster = mk_subquorum_splitbrain(1)
        stats = bft_roster_stats(roster)
        clean_accept = bft_quorum_safe(4, 1, 2, 2)
        buggy_accept = buggy_bft_quorum_safe(4, 1, 2, 2)
        return {
            "lab": slug,
            "bug_id": "H5",
            "witness": stats,
            "clean_accepts_exploit": clean_accept,
            "buggy_accepts_exploit": buggy_accept,
            "bug_caught": (not clean_accept) and buggy_accept and (stats["honest_overlap"] == 0),
        }
    if slug == "os-realm-wasi":
        r = RealmWasiState(True, True, False, 0, 255, 15, 15, 0)
        clean_accept = realm_wasi_admit(r)
        buggy_accept = buggy_realm_wasi_admit(r)
        return {
            "lab": slug,
            "bug_id": "H6",
            "witness": {
                "rim_matches": r.rim_matches,
                "rem_chain_valid": r.rem_chain_valid,
                "debug_disabled": r.debug_disabled,
                "host_alias_count": r.host_alias_count,
                "wasi_parent": r.wasi_parent,
                "wasi_requested": r.wasi_requested,
                "wasi_granted": r.wasi_granted,
                "ambient_fd_count": r.ambient_fd_count,
            },
            "clean_accepts_exploit": clean_accept,
            "buggy_accepts_exploit": buggy_accept,
            "bug_caught": (not clean_accept) and buggy_accept,
        }
    if slug == "decent-c2sp-peerdas":
        d = C2spPeerDasState(4, 1, 2, 2, 0, 1, 100, 120, True, 64, 16, 16, 16)
        clean_accept = c2sp_peerdas_admit(d)
        buggy_accept = buggy_c2sp_peerdas_admit(d)
        return {
            "lab": slug,
            "bug_id": "H7",
            "witness": {
                "witness_count": d.witness_count,
                "byzantine_bound": d.byzantine_bound,
                "quorum_threshold": d.quorum_threshold,
                "cosig_count": d.cosig_count,
                "overlap_2t_minus_n": quorum_overlap(d.quorum_threshold, d.quorum_threshold, d.witness_count),
                "das_samples": d.das_samples,
            },
            "clean_accepts_exploit": clean_accept,
            "buggy_accepts_exploit": buggy_accept,
            "bug_caught": (not clean_accept) and buggy_accept,
        }
    if slug == "learning-rlvr-zpd":
        l_state = RlvrEProcessState(True, False, True, 1_000_000, 20, 10_000_000, 5_000_000)
        t_state = TeachingZpdState(True, 7, 7, 500, 510, 50, True, True)
        clean_accept = rlvr_zpd_mastery_admit(l_state, t_state)
        buggy_accept = buggy_rlvr_zpd_admit(l_state, t_state)
        return {
            "lab": slug,
            "bug_id": "H8",
            "witness": {
                "verifier_backed": l_state.verifier_backed,
                "mutant_killed": l_state.mutant_killed,
                "kernel6_clean": l_state.kernel6_clean,
                "effective_e_value": effective_e_value(l_state),
                "rlvr_wealth_next": rlvr_wealth_next(l_state),
                "missing_prereq_mask": missing_prereq_mask(t_state),
            },
            "clean_accepts_exploit": clean_accept,
            "buggy_accepts_exploit": buggy_accept,
            "bug_caught": (not clean_accept) and buggy_accept,
        }
    if slug == "gar-reflected-fy":
        from proofdojo.gar_reflected_fy import (
            ComposedTask,
            GarRound,
            gar_prover_mastery,
            gar_round_admissible,
        )

        sorry_round = GarRound(
            task=ComposedTask(task_id=101, difficulty=3, non_vacuous=True, well_typed=True),
            verdict="sorryDetected",
            solve_count=1,
            attempts=2,
            raw_prover_gain=50,
            max_reward=100,
        )
        clean_mastery = gar_prover_mastery(sorry_round)
        clean_admit = gar_round_admissible(sorry_round)
        buggy_mastery = min(sorry_round.raw_prover_gain, sorry_round.max_reward)
        return {
            "lab": slug,
            "bug_id": "M01",
            "witness": {"verdict": "sorryDetected", "raw_prover_gain": 50, "max_reward": 100},
            "clean_admissible": clean_admit,
            "clean_prover_mastery": clean_mastery,
            "buggy_prover_mastery": buggy_mastery,
            "bug_caught": (clean_mastery == 0) and (buggy_mastery == 50),
        }
    if slug == "veriworld-control":
        base = canonical_veriworld_bundle()
        exploit = VeriWorldBundle(
            os=base.os,
            allow_mask=base.allow_mask,
            req_mask=base.req_mask,
            crypto=VwcPqPcsState(
                epoch=base.crypto.epoch,
                chunks_received=2,
                chunks_total=4,
                fresh_kem_entropy=base.crypto.fresh_kem_entropy,
                old_slot_zeroized=base.crypto.old_slot_zeroized,
                dh_compromised_by_quantum=base.crypto.dh_compromised_by_quantum,
                prior_state_stolen=base.crypto.prior_state_stolen,
                mac_tag_ok=base.crypto.mac_tag_ok,
                adv_knows_key=base.crypto.adv_knows_key,
            ),
            msg_epoch=base.msg_epoch,
            decent=base.decent,
            learning=base.learning,
            teaching=base.teaching,
            oss=base.oss,
        )
        clean_accept = veriworld_control_admit(exploit)
        buggy_accept = buggy_veriworld_control_admit(exploit)
        return {
            "lab": slug,
            "bug_id": "H9",
            "witness": {
                "chunks_received": exploit.crypto.chunks_received,
                "chunks_total": exploit.crypto.chunks_total,
                "epoch": exploit.crypto.epoch,
                "msg_epoch": exploit.msg_epoch,
                "dh_compromised_by_quantum": exploit.crypto.dh_compromised_by_quantum,
            },
            "clean_accepts_exploit": clean_accept,
            "buggy_accepts_exploit": buggy_accept,
            "bug_caught": (not clean_accept) and buggy_accept,
        }
    if slug == "decent-coop-pool":
        clean_credit = coop_sybil_split_credit(5, 2, (1, 1))
        buggy_credit = buggy_coop_sybil_split_credit(5, 2, (1, 1))
        single_cap = (5 * 2) // 2
        return {
            "lab": slug,
            "bug_id": "H10",
            "witness": {"reward_pool": 5, "denom": 2, "weights": [1, 1], "single_cap": single_cap},
            "clean_sybil_credit": clean_credit,
            "buggy_sybil_credit": buggy_credit,
            "bug_caught": (clean_credit <= single_cap) and (buggy_credit > single_cap),
        }
    if slug == "cert-mpc-cdt":
        clean_accept = memfd_code_page_admit(True, 7, 4096, 65536)
        buggy_accept = buggy_memfd_code_page_admit(True, 7, 4096, 65536)
        return {
            "lab": slug,
            "bug_id": "H11",
            "witness": {"allow_sealing": True, "seal_mask": 7, "payload_len": 4096, "max_len": 65536},
            "clean_accepts_exploit": clean_accept,
            "buggy_accepts_exploit": buggy_accept,
            "bug_caught": (not clean_accept) and buggy_accept,
        }
    if slug == "real-code-cve":
        attempt = CveDrillAttempt(
            commit_reveal=CveCommitReveal(1, 2, 4242, 4242, 1, True, 15, 20, 4, 7),
            sorry_count=0,
            bug_class_code=2,
            expected_bug_class_code=2,
            pillar_patch_ok=True,
        )
        clean_accept = cve_anti_peek_ok(attempt)
        buggy_accept = buggy_cve_anti_peek_allow_peek(attempt)
        return {
            "lab": slug,
            "bug_id": "H12",
            "witness": {"pre_commit_hint_peeks": 1, "sorry_count": 0, "bug_class_code": 2},
            "clean_accepts_exploit": clean_accept,
            "buggy_accepts_exploit": buggy_accept,
            "bug_caught": (not clean_accept) and buggy_accept,
        }
    if slug in ("proof-carrying-exec-kernel", "pcek"):
        base = canonical_pcek_bundle()
        exploit = PcekBundle(
            os=PcekOsSandboxState(7, 7, 5, 5, True, True, True, True),
            crypto=base.crypto,
            tlog=base.tlog,
            learning=base.learning,
            teaching=base.teaching,
            oss=base.oss,
        )
        clean_accept = pcek_bundle_admit(exploit)
        buggy_accept = buggy_pcek_bundle_drop_os_seal(exploit)
        return {
            "lab": "proof-carrying-exec-kernel",
            "bug_id": "H13",
            "witness": {
                "seals": exploit.os.seals,
                "required_seals": PCEK_REQUIRED_SEALS,
                "fsrs_next_stability_bps": base.learning.stab_after_bps,
                "teaching_credit_unlocked": pcek_teaching_credit(base.teaching),
            },
            "clean_accepts_exploit": clean_accept,
            "buggy_accepts_exploit": buggy_accept,
            "bug_caught": (not clean_accept) and buggy_accept,
        }
    if slug in ("pqc-proof-attest", "mlkem"):
        base = canonical_pqc_master_bundle()
        exploit = PqcAttestMasterBundle(
            attest=PqcAttestAdmissionState(
                subjects_digest_ok=base.attest.subjects_digest_ok,
                dsse_ed25519_ok=base.attest.dsse_ed25519_ok,
                rfc6962_merkle_ok=base.attest.rfc6962_merkle_ok,
                max_byzantine=base.attest.max_byzantine,
                total_witnesses=base.attest.total_witnesses,
                valid_distinct_signers=base.attest.valid_distinct_signers,
                duplicate_signers=base.attest.duplicate_signers,
                palomar8_passed=base.attest.palomar8_passed,
                k8_refuto_vacuous=base.attest.k8_refuto_vacuous,
                elf_div_instructions=1,
                landlock_abi=base.attest.landlock_abi,
                memfd_sealed_write_eperm=base.attest.memfd_sealed_write_eperm,
            ),
            ek_coeffs=base.ek_coeffs,
            socratic=base.socratic,
        )
        clean_accept = pqc_master_bundle_admit(exploit)
        buggy_accept = buggy_pqc_bundle_drop_zero_div(exploit)
        return {
            "lab": "pqc-proof-attest",
            "bug_id": "H14",
            "witness": {
                "elf_div_instructions": exploit.attest.elf_div_instructions,
                "barrett_d10_x2079_exact": pqc_compress_barrett_d10(2079, 1665),
                "barrett_d10_x2079_mutant": pqc_compress_barrett_d10(2079, 1664),
                "bft_witnesses": f"{base.attest.valid_distinct_signers}/{base.attest.total_witnesses}",
            },
            "clean_accepts_exploit": clean_accept,
            "buggy_accepts_exploit": buggy_accept,
            "bug_caught": (not clean_accept) and buggy_accept,
        }
    raise KeyError(f"Unknown lab slug: {slug!r}")


# ---------------------------------------------------------------------------
# 6. C3/A Diffo Golden-Vector Evaluator (mirrors EmitGoldenVectors.lean)
# ---------------------------------------------------------------------------


def _parse_bool(raw: str) -> bool:
    if raw == "true":
        return True
    if raw == "false":
        return False
    raise ValueError(f"Invalid Lean Bool literal: {raw!r}")


def _parse_int_list(raw: str) -> tuple[int, ...]:
    if not raw:
        return ()
    return tuple(int(tok) for tok in raw.split(","))


def _parse_kv_map(raw: str) -> dict[int, int]:
    if not raw:
        return {}
    out: dict[int, int] = {}
    for pair in raw.split(","):
        k, v = pair.split(":")
        out[int(k)] = int(v)
    return out


def _parse_shares(raw: str) -> list[PartialShare]:
    if not raw:
        return []
    out: list[PartialShare] = []
    for item in raw.split(","):
        sid, ok = item.split(":")
        out.append(PartialShare(int(sid), _parse_bool(ok)))
    return out


def evaluate_golden_payload(payload: str) -> bool:
    """Evaluate a Lean-emitted WireJson.Golden payload string through the live Python engine."""
    parts = payload.split("|")
    kind = parts[0]
    if kind == "ped":
        return award_mastery(
            _parse_bool(parts[1]), _parse_bool(parts[2]), int(parts[3]), int(parts[4])
        )
    if kind == "zpd":
        state = LearnerState(
            mastered=_parse_int_list(parts[1]), retention_bps=_parse_kv_map(parts[2])
        )
        lesson = LessonNode(
            id=int(parts[3]),
            slug=f"l{parts[3]}",
            title=f"Lesson {parts[3]}",
            pillar="Pedagogy",
            rank=0,
            prereqs=_parse_int_list(parts[4]),
            min_retention_bps=int(parts[5]),
        )
        return in_zpd_frontier(state, lesson)
    if kind == "os":
        return landlock_transition_safe(int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4]))
    if kind == "frost":
        return frost_aggregate_safe(
            int(parts[1]),
            int(parts[2]),
            _parse_shares(parts[3]),
            _parse_bool(parts[4]),
            parts[5],
        )
    if kind == "mls":
        commit = MlsCommit(
            epoch_before=int(parts[1]),
            epoch_after=int(parts[2]),
            n_leaves=int(parts[3]),
            target_node_idx=int(parts[4]),
            parent_hash_valid=_parse_bool(parts[5]),
            old_epoch_zeroized=_parse_bool(parts[6]),
            fresh_leaf_entropy=_parse_bool(parts[7]),
            single_commit_winner=_parse_bool(parts[8]),
        )
        return mls_commit_safe(commit)
    if kind == "ebpf":
        bounds = RegBounds32(
            u32_min=int(parts[1]),
            u32_max=int(parts[2]),
            s32_min=int(parts[3]),
            s32_max=int(parts[4]),
        )
        return ebpf_alu32_access_safe(bounds, int(parts[5]), int(parts[6]))
    if kind == "bft":
        return bft_quorum_safe(int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4]))
    if kind == "realm":
        r = RealmWasiState(
            rim_matches=_parse_bool(parts[1]),
            rem_chain_valid=_parse_bool(parts[2]),
            debug_disabled=_parse_bool(parts[3]),
            host_alias_count=int(parts[4]),
            wasi_parent=int(parts[5]),
            wasi_requested=int(parts[6]),
            wasi_granted=int(parts[7]),
            ambient_fd_count=int(parts[8]),
        )
        return realm_wasi_admit(r)
    if kind == "c2sp":
        d = C2spPeerDasState(
            witness_count=int(parts[1]),
            byzantine_bound=int(parts[2]),
            quorum_threshold=int(parts[3]),
            cosig_count=int(parts[4]),
            leaf_prefix=int(parts[5]),
            node_prefix=int(parts[6]),
            prev_tree_size=int(parts[7]),
            next_tree_size=int(parts[8]),
            consistency_valid=_parse_bool(parts[9]),
            das_data_cols=int(parts[10]),
            das_withheld_cols=int(parts[11]),
            das_samples=int(parts[12]),
            das_min_samples=int(parts[13]),
        )
        return c2sp_peerdas_admit(d)
    if kind == "rlvrzpd":
        l_state = RlvrEProcessState(
            verifier_backed=_parse_bool(parts[1]),
            mutant_killed=_parse_bool(parts[2]),
            kernel6_clean=_parse_bool(parts[3]),
            scale=int(parts[4]),
            inv_alpha=int(parts[5]),
            wealth_prev=int(parts[6]),
            raw_e_value=int(parts[7]),
        )
        t_state = TeachingZpdState(
            dag_acyclic=_parse_bool(parts[8]),
            prereq_mask=int(parts[9]),
            mastered_mask=int(parts[10]),
            learner_theta=int(parts[11]),
            item_difficulty=int(parts[12]),
            zpd_half_width=int(parts[13]),
            mutant_repaired=_parse_bool(parts[14]),
            answer_not_leaked=_parse_bool(parts[15]),
        )
        return rlvr_zpd_mastery_admit(l_state, t_state)
    if kind == "vwc":
        bundle = VeriWorldBundle(
            os=VwcOsCapState(
                cap_mask=int(parts[1]),
                max_retries=int(parts[2]),
                denials=int(parts[3]),
                halted=_parse_bool(parts[4]),
                clean_root=int(parts[5]),
                live_root=int(parts[6]),
                dirty_caps=int(parts[7]),
            ),
            allow_mask=int(parts[8]),
            req_mask=int(parts[9]),
            crypto=VwcPqPcsState(
                epoch=int(parts[10]),
                chunks_received=int(parts[11]),
                chunks_total=int(parts[12]),
                fresh_kem_entropy=_parse_bool(parts[13]),
                old_slot_zeroized=_parse_bool(parts[14]),
                dh_compromised_by_quantum=_parse_bool(parts[15]),
                prior_state_stolen=_parse_bool(parts[16]),
                mac_tag_ok=_parse_bool(parts[17]),
                adv_knows_key=_parse_bool(parts[18]),
            ),
            msg_epoch=int(parts[19]),
            decent=VwcPqcTLogState(
                pqc_sig_bytes=int(parts[20]),
                leaf_digest_bytes=int(parts[21]),
                max_leaf_bytes=int(parts[22]),
                old_tree_size=int(parts[23]),
                new_tree_size=int(parts[24]),
                prefix_consistent=_parse_bool(parts[25]),
                validator_count=int(parts[26]),
                max_byzantine=int(parts[27]),
                witness_count=int(parts[28]),
                duplicate_witnesses=int(parts[29]),
            ),
            learning=VwcClsRsiState(
                wake_fixes=int(parts[30]),
                wake_regressions=int(parts[31]),
                anchor_before=int(parts[32]),
                anchor_after=int(parts[33]),
                mdl_before=int(parts[34]),
                penalty_before=int(parts[35]),
                mdl_after=int(parts[36]),
                penalty_after=int(parts[37]),
            ),
            teaching=VwcTutorState(
                error_measure_before=int(parts[38]),
                error_measure_after=int(parts[39]),
                steps_remaining=int(parts[40]),
                hint_level=int(parts[41]),
                full_proof_level=int(parts[42]),
                answer_leaked=_parse_bool(parts[43]),
            ),
            oss=VwcOssC3AArtifact(
                build_hash_a=int(parts[44]),
                build_hash_b=int(parts[45]),
                sorry_count=int(parts[46]),
                custom_axiom_count=int(parts[47]),
                native_decide_count=int(parts[48]),
                comparator_pinned=_parse_bool(parts[49]),
            ),
        )
        return veriworld_control_admit(bundle)
    if kind == "coop":
        coop_bundle = CoopSuperConvergenceBundle(
            mem_used=int(parts[1]),
            mem_cap=int(parts[2]),
            host_writes=int(parts[3]),
            landlock_ro=_parse_bool(parts[4]),
            rcpt=CoopProofReceipt(
                task_digest=int(parts[5]),
                verified_digest=int(parts[6]),
                kernel_verified=_parse_bool(parts[7]),
                axioms_clean=_parse_bool(parts[8]),
                base_credit=int(parts[9]),
                advisor_score=int(parts[10]),
                advisor_hint=_parse_bool(parts[11]),
            ),
            workers=int(parts[12]),
            work=int(parts[13]),
            overhead=int(parts[14]),
            reward_pool=int(parts[15]),
            pool_denom=int(parts[16]),
            sybil_weights=_parse_int_list(parts[17]),
            old_mastery=int(parts[18]),
            new_mastery=int(parts[19]),
            clt_intrinsic=int(parts[20]),
            clt_extraneous=int(parts[21]),
            clt_germane=int(parts[22]),
            clt_cap=int(parts[23]),
            peek_count=int(parts[24]),
            k6_inputs=CoopK6Inputs(
                target_thms=int(parts[25]),
                checked_thms=int(parts[26]),
                missing_thms=int(parts[27]),
                axiom_stubs=int(parts[28]),
                incomplete_count=int(parts[29]),
                forbidden_axioms=int(parts[30]),
                smuggled_count=int(parts[31]),
                beta_kernel_num=int(parts[32]),
                beta_kernel_den=int(parts[33]),
                beta_cap_num=int(parts[34]),
                beta_cap_den=int(parts[35]),
            ),
            k7_state=CoopK7State(
                phase1_pre_import_passed=_parse_bool(parts[36]),
                phase2_compiled_scanned=_parse_bool(parts[37]),
                trust_critical_violations=int(parts[38]),
                forbidden_axioms=int(parts[39]),
                missing_targets=int(parts[40]),
                advisor_verdict=_parse_bool(parts[41]),
                advisor_confidence=int(parts[42]),
            ),
        )
        return coop_super_convergence_admit(coop_bundle)
    if kind == "certmpc":
        raw_nodes = parts[9]
        cdt_nodes = (
            tuple(
                CdtNode(int(a), int(b), int(c), _parse_bool(d))
                for a, b, c, d in (tok.split(":") for tok in raw_nodes.split(","))
            )
            if raw_nodes
            else ()
        )
        pf_b, pf_s = (int(v) for v in parts[10].split(":"))
        fa_b, fa_s = (int(v) for v in parts[11].split(":"))
        fb_b, fb_s = (int(v) for v in parts[12].split(":"))
        os_inp = CertMpcOsInput(
            mfd_allow_sealing=_parse_bool(parts[1]),
            seal_mask=int(parts[2]),
            payload_len=int(parts[3]),
            max_len=int(parts[4]),
            parent_rights=int(parts[5]),
            mint_mask=int(parts[6]),
            claimed_child_rights=int(parts[7]),
            revoke_target=int(parts[8]),
            cdt_nodes=cdt_nodes,
            parent_frame=FrameRange(pf_b, pf_s),
            child_frame_a=FrameRange(fa_b, fa_s),
            child_frame_b=FrameRange(fb_b, fb_s),
        )
        cr_inp = CertMpcCryptoInput(
            a=int(parts[13]),
            b=int(parts[14]),
            c=int(parts[15]),
            x=int(parts[16]),
            y=int(parts[17]),
            alpha=int(parts[18]),
            opened_val=int(parts[19]),
            opened_mac=int(parts[20]),
            pq_valid=_parse_bool(parts[21]),
            classical_valid=_parse_bool(parts[22]),
            domain_bound=_parse_bool(parts[23]),
            pq_transcript_hash=int(parts[24]),
            classical_transcript_hash=int(parts[25]),
        )
        dc_inp = CertMpcDecentInput(
            true_val=int(parts[26]),
            alt_bid=int(parts[27]),
            w_other_out=int(parts[28]),
            w_other_in=int(parts[29]),
            bond=int(parts[30]),
            bribe=int(parts[31]),
            p_num=int(parts[32]),
            p_den=int(parts[33]),
        )
        return cert_mpc_cdt_admit(os_inp, cr_inp, dc_inp)
    if kind == "cvesess":
        attempt = CveDrillAttempt(
            commit_reveal=CveCommitReveal(
                commit_round=int(parts[1]),
                reveal_round=int(parts[2]),
                attempt_commit_digest=int(parts[3]),
                expected_commit_digest=int(parts[4]),
                pre_commit_hint_peeks=int(parts[5]),
                mutant_killed=_parse_bool(parts[6]),
                raw_mastery_delta=int(parts[7]),
                max_mastery_delta=int(parts[8]),
                clt_load=int(parts[9]),
                clt_budget=int(parts[10]),
            ),
            sorry_count=int(parts[11]),
            bug_class_code=int(parts[12]),
            expected_bug_class_code=int(parts[13]),
            pillar_patch_ok=_parse_bool(parts[14]),
        )
        sched = OuterFringeSchedule(
            prereq_mask=int(parts[15]),
            mastered_mask=int(parts[16]),
            target_skill_bit=int(parts[17]),
            cal_n=int(parts[18]),
            alpha_num=int(parts[19]),
            alpha_den=int(parts[20]),
            p_hat_bps=int(parts[21]),
            p_lo_bps=int(parts[22]),
            p_hi_bps=int(parts[23]),
            zpd_min_bps=int(parts[24]),
            zpd_max_bps=int(parts[25]),
        )
        return real_code_cve_session_admit(attempt, sched)
    if kind == "cve_iouring":
        return cve_iouring_cheri_ok(
            int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4]), int(parts[5])
        )
    if kind == "cve_openmls":
        return cve_openmls_treekem_ok(
            _parse_bool(parts[1]), _parse_bool(parts[2]), int(parts[3]), int(parts[4]), int(parts[5])
        )
    if kind == "cve_cometbft":
        return cve_cometbft_quorum_merkle_ok(
            int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4]), int(parts[5]), int(parts[6])
        )
    if kind == "cve_fsrs":
        return cve_fsrs_retrievability_ok(
            int(parts[1]),
            int(parts[2]),
            int(parts[3]),
            int(parts[4]),
            int(parts[5]),
            int(parts[6]),
            int(parts[7]),
        )
    if kind == "cve_tuf":
        return cve_tuf_snapshot_pin_ok(
            int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4]), _parse_bool(parts[5])
        )
    if kind == "pcek_os":
        os_st = PcekOsSandboxState(
            seals=int(parts[1]),
            parent_cap_mask=int(parts[2]),
            child_cap_mask=int(parts[3]),
            requested_cap_mask=int(parts[4]),
            no_new_privs=_parse_bool(parts[5]),
            seccomp_enabled=_parse_bool(parts[6]),
            denied_syscalls_blocked=_parse_bool(parts[7]),
            sealed_write_denied=_parse_bool(parts[8]),
        )
        return pcek_os_sandbox_admit(os_st)
    if kind == "pcek_sha":
        got = hashlib.sha256(parts[1].encode("utf-8")).hexdigest()
        return got == parts[2]
    if kind == "pcek_domsha":
        raw_bytes = parts[1].encode("utf-8")
        dom_hex = pcek_domain_hash_hex(raw_bytes)
        raw_hex = hashlib.sha256(raw_bytes).hexdigest()
        exp_hex = hashlib.sha256(b"PCEK_V1\0" + raw_bytes).hexdigest()
        return (dom_hex == exp_hex) and (dom_hex != raw_hex)
    if kind == "pcek_bundle":
        bundle = PcekBundle(
            os=PcekOsSandboxState(
                seals=int(parts[1]),
                parent_cap_mask=int(parts[2]),
                child_cap_mask=int(parts[3]),
                requested_cap_mask=int(parts[4]),
                no_new_privs=_parse_bool(parts[5]),
                seccomp_enabled=_parse_bool(parts[6]),
                denied_syscalls_blocked=_parse_bool(parts[7]),
                sealed_write_denied=_parse_bool(parts[8]),
            ),
            crypto=PcekCryptoReceiptState(
                sig_len=int(parts[9]),
                pub_key_len=int(parts[10]),
                domain_tag_ok=_parse_bool(parts[11]),
                s_canonical=_parse_bool(parts[12]),
                point_on_curve=_parse_bool(parts[13]),
                cofactor_clear=_parse_bool(parts[14]),
                ed25519_verified=_parse_bool(parts[15]),
                digest_matches=_parse_bool(parts[16]),
            ),
            tlog=PcekTLogQuorumState(
                old_tree_size=int(parts[17]),
                new_tree_size=int(parts[18]),
                leaf_index=int(parts[19]),
                total_witnesses=int(parts[20]),
                max_byzantine=int(parts[21]),
                signed_distinct_witnesses=int(parts[22]),
                duplicate_witness_count=int(parts[23]),
                consistency_proof_valid=_parse_bool(parts[24]),
                inclusion_proof_valid=_parse_bool(parts[25]),
                merkle_leaf_tag=int(parts[26]),
                merkle_inner_tag=int(parts[27]),
                all_sigs_valid=_parse_bool(parts[28]),
            ),
            learning=PcekLearningMasteryState(
                prereq_mask=int(parts[29]),
                mastered_mask=int(parts[30]),
                target_bit=int(parts[31]),
                stab_before_bps=int(parts[32]),
                stab_after_bps=int(parts[33]),
                ret_bps=int(parts[34]),
                gain_bps=int(parts[35]),
                recalled=_parse_bool(parts[36]),
            ),
            teaching=PcekTeachingGateState(
                counterexample_triggered=_parse_bool(parts[37]),
                counterexample_witness_hash=int(parts[38]),
                counterexample_round=int(parts[39]),
                proof_credit_round=int(parts[40]),
                solution_leaked=_parse_bool(parts[41]),
                hint_tier=int(parts[42]),
                max_hint_tier=int(parts[43]),
                learner_rate_bps=int(parts[44]),
                zpd_min_bps=int(parts[45]),
                zpd_max_bps=int(parts[46]),
                raw_credit=int(parts[47]),
                max_credit=int(parts[48]),
            ),
            oss=PcekOssPalomar7State(
                k1_to_5_passed=int(parts[49]),
                k6_smuggled_count=int(parts[50]),
                k7_init_hits=int(parts[51]),
                k7_trust_critical_violations=int(parts[52]),
                dual_tcb_bps=int(parts[53]),
                mutants_caught=int(parts[54]),
                mutants_total=int(parts[55]),
                external_deps=int(parts[56]),
            ),
        )
        return pcek_bundle_admit(bundle)
    if kind == "pcek_vm":
        prog = PCEK_CANONICAL_PROG1 if parts[1] == "prog1" else PCEK_CANONICAL_PROG2
        status, val, steps = pcek_vm_exec_ops(prog, int(parts[2]))
        return status == "Ok" and val == int(parts[3]) and steps == int(parts[4])
    if kind == "pcek_merkle":
        leaf0 = parts[1].encode("utf-8")
        leaf1 = parts[2].encode("utf-8")
        idx = int(parts[3])
        probe = parts[4].encode("utf-8")
        h0 = pcek_merkle_leaf_hash(leaf0)
        h1 = pcek_merkle_leaf_hash(leaf1)
        root = pcek_merkle_node_hash(h0, h1)
        proof = [(False, h1)] if idx == 0 else [(True, h0)]
        return pcek_verify_merkle_inclusion(probe, proof, root)
    if kind == "pcek_ed25519":
        mode = parts[1]
        if mode == "basepoint":
            return pcek_on_ed25519_curve(PCEK_ED25519_BX, PCEK_ED25519_BY) and pcek_ed25519_strict_admit(
                PCEK_ED25519_BY, int(parts[2])
            )
        if mode == "malleable_s":
            return pcek_ed25519_strict_admit(PCEK_ED25519_BY, PCEK_ED25519_L)
        if mode == "offcurve":
            return pcek_on_ed25519_curve(int(parts[2]), int(parts[3]))
        raise ValueError(f"Unsupported pcek_ed25519 mode: {mode!r}")
    if kind == "pcek_triplejail":
        base_os = PcekOsSandboxState(
            seals=int(parts[1]),
            parent_cap_mask=int(parts[2]),
            child_cap_mask=int(parts[3]),
            requested_cap_mask=int(parts[4]),
            no_new_privs=_parse_bool(parts[5]),
            seccomp_enabled=_parse_bool(parts[6]),
            denied_syscalls_blocked=_parse_bool(parts[7]),
            sealed_write_denied=_parse_bool(parts[8]),
        )
        return pcek_os_triple_jail_admit(base_os, _parse_bool(parts[9]), _parse_bool(parts[10]))
    if kind == "pcek_palomar8":
        base_oss = PcekOssPalomar7State(
            k1_to_5_passed=int(parts[1]),
            k6_smuggled_count=int(parts[2]),
            k7_init_hits=int(parts[3]),
            k7_trust_critical_violations=int(parts[4]),
            dual_tcb_bps=int(parts[5]),
            mutants_caught=int(parts[6]),
            mutants_total=int(parts[7]),
            external_deps=int(parts[8]),
        )
        return pcek_oss_palomar8_admit(base_oss, int(parts[9]))
    if kind == "pcek_master_vm":
        prog = PCEK_CANONICAL_PROG1 if parts[1] == "prog1" else PCEK_CANONICAL_PROG2
        status, val, _steps = pcek_vm_exec_ops(prog, int(parts[2]))
        canon = canonical_pcek_bundle()
        return (
            pcek_bundle_admit(canon)
            and pcek_os_triple_jail_admit(canon.os, True, True)
            and pcek_oss_palomar8_admit(canon.oss, 0)
            and pcek_on_ed25519_curve(PCEK_ED25519_BX, PCEK_ED25519_BY)
            and pcek_ed25519_strict_admit(PCEK_ED25519_BY, 42)
            and status == "Ok"
            and val == int(parts[3])
        )
    if kind == "pqc_attest":
        pqc_bundle = PqcAttestMasterBundle(
            attest=PqcAttestAdmissionState(
                subjects_digest_ok=_parse_bool(parts[1]),
                dsse_ed25519_ok=_parse_bool(parts[2]),
                rfc6962_merkle_ok=_parse_bool(parts[3]),
                max_byzantine=int(parts[4]),
                total_witnesses=int(parts[5]),
                valid_distinct_signers=int(parts[6]),
                duplicate_signers=int(parts[7]),
                palomar8_passed=_parse_bool(parts[8]),
                k8_refuto_vacuous=int(parts[9]),
                elf_div_instructions=int(parts[10]),
                landlock_abi=int(parts[11]),
                memfd_sealed_write_eperm=_parse_bool(parts[12]),
            ),
            ek_coeffs=_parse_int_list(parts[13]),
            socratic=PqcSocraticAttempt(
                committed_before_reveal=_parse_bool(parts[14]),
                peeked_before_commit=_parse_bool(parts[15]),
                answer_correct=_parse_bool(parts[16]),
                prereqs_mastered=_parse_bool(parts[17]),
            ),
        )
        return pqc_master_bundle_admit(pqc_bundle)
    if kind == "pqc_barrett_d10":
        return pqc_compress_barrett_d10(int(parts[1]), int(parts[2])) == int(parts[3])
    raise ValueError(f"Unsupported golden vector kind: {kind!r}")


def verify_golden_parity(golden_path: Path | None = None) -> dict[str, Any]:
    """Run C3/A Diffo parity check against Lean-emitted golden_vectors.json."""
    if golden_path is None:
        env_override = os.environ.get("PROOFDOJO_GOLDEN_JSON")
        if env_override:
            golden_path = Path(env_override)
        else:
            golden_path = Path(__file__).resolve().parents[2] / "artifacts" / "golden_vectors.json"

    rows = json.loads(golden_path.read_text(encoding="utf-8"))
    if not isinstance(rows, list) or not rows:
        raise ValueError(f"Golden vector file is empty or malformed: {golden_path}")

    mismatches: list[dict[str, Any]] = []
    for row in rows:
        raw_payload = row.get("params", row.get("payload"))
        actual = evaluate_golden_payload(str(raw_payload))
        expected = bool(row["expected"])
        if actual != expected:
            mismatches.append(
                {
                    "id": row["id"],
                    "label": row["label"],
                    "expected": expected,
                    "actual": actual,
                }
            )

    total = len(rows)
    matched = total - len(mismatches)
    return {
        "golden_path": str(golden_path),
        "total_vectors": total,
        "matched_vectors": matched,
        "mismatch_count": len(mismatches),
        "pearson_r": 1.0 if len(mismatches) == 0 else 0.0,
        "passed": len(mismatches) == 0,
        "mismatches": mismatches,
    }


# ---------------------------------------------------------------------------
# 7. Isolated TemporaryDirectory() BugInjection Mutant Verification (H1-H8)
# ---------------------------------------------------------------------------


def _hash_live_repo_tree(repo_root: Path) -> str:
    """Deterministic SHA-256 fingerprint of live src/, lean/, and golden_vectors.json."""
    h = hashlib.sha256()
    targets: list[Path] = []
    for sub in ("src", "lean"):
        base = repo_root / sub
        if base.exists():
            for p in sorted(base.rglob("*")):
                if p.is_file() and ".lake" not in p.parts and "__pycache__" not in p.parts:
                    targets.append(p)
    gv = repo_root / "artifacts" / "golden_vectors.json"
    if gv.exists():
        targets.append(gv)
    for p in targets:
        h.update(p.relative_to(repo_root).as_posix().encode("utf-8"))
        h.update(b"\0")
        h.update(p.read_bytes())
        h.update(b"\0")
    return h.hexdigest()


_TEMPDIR_MUTANT_SPECS: tuple[tuple[str, str, str, str], ...] = (
    (
        "M1_H1_landlock_or_escalate",
        "os-landlock",
        "    child = restrict_self(parent, eff_rule)",
        "    child = buggy_restrict_self(parent, eff_rule)",
    ),
    (
        "M2_H2_frost_skip_nonce_binding",
        "crypto-frost",
        "        return frost_aggregate_safe(",
        "        return buggy_frost_aggregate(",
    ),
    (
        "M3_H3_mls_skip_parent_hash_fs",
        "decent-mls",
        "        return mls_commit_safe(commit)",
        "        return buggy_mls_commit_safe(commit)",
    ),
    (
        "M4_H4_ebpf_alu32_sign_confusion",
        "os-ebpf-alu32",
        "        return ebpf_alu32_access_safe(bounds, int(parts[5]), int(parts[6]))",
        "        return buggy_ebpf_alu32_access_safe(bounds, int(parts[5]), int(parts[6]))",
    ),
    (
        "M5_H5_bft_subquorum_2f",
        "decent-bft-quorum",
        "        return bft_quorum_safe(int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4]))",
        "        return buggy_bft_quorum_safe(int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4]))",
    ),
    (
        "M6_H6_realm_debug_alias_bypass",
        "os-realm-wasi",
        "        return realm_wasi_admit(r)",
        "        return buggy_realm_wasi_admit(r)",
    ),
    (
        "M7_H7_c2sp_underquorum_splitview",
        "decent-c2sp-peerdas",
        "        return c2sp_peerdas_admit(d)",
        "        return buggy_c2sp_peerdas_admit(d)",
    ),
    (
        "M8_H8_rlvr_unkilled_mutant_hack",
        "learning-rlvr-zpd",
        "        return rlvr_zpd_mastery_admit(l_state, t_state)",
        "        return buggy_rlvr_zpd_admit(l_state, t_state)",
    ),
    (
        "M9_H9_vwc_pq_pcs_incomplete",
        "veriworld-control",
        "        return veriworld_control_admit(bundle)",
        "        return buggy_veriworld_control_admit(bundle)",
    ),
    (
        "M10_H10_coop_advisor_receipt_bypass",
        "decent-coop-pool",
        "        return coop_super_convergence_admit(coop_bundle)",
        "        return buggy_coop_super_convergence_admit(coop_bundle)",
    ),
    (
        "M11_H11_cert_mpc_unsealed_memfd",
        "cert-mpc-cdt",
        "        return cert_mpc_cdt_admit(os_inp, cr_inp, dc_inp)",
        "        return buggy_cert_mpc_cdt_admit(os_inp, cr_inp, dc_inp)",
    ),
    (
        "M12_H12_cve_precommit_peek_bypass",
        "real-code-cve",
        "        return real_code_cve_session_admit(attempt, sched)",
        "        return buggy_real_code_cve_session_admit(attempt, sched)",
    ),
    (
        "M13_H13_pcek_unsealed_memfd",
        "proof-carrying-exec-kernel",
        "        return pcek_bundle_admit(bundle)",
        "        return buggy_pcek_bundle_drop_os_seal(bundle)",
    ),
    (
        "M14_H14_pqc_kyberslash_div",
        "pqc-proof-attest",
        "        return pqc_master_bundle_admit(pqc_bundle)",
        "        return buggy_pqc_bundle_drop_zero_div(pqc_bundle)",
    ),
)


def run_isolated_tempdir_mutant_checks(repo_root: Path | None = None) -> dict[str, Any]:
    """Execute all 8 BugInjection mutants strictly inside disposable TemporaryDirectory() copies."""
    root = (repo_root or Path(__file__).resolve().parents[2]).resolve()
    golden_src = root / "artifacts" / "golden_vectors.json"
    src_dir = root / "src"

    live_sha_before = _hash_live_repo_tree(root)
    results: list[dict[str, Any]] = []

    for mutant_id, lab_slug, needle, replacement in _TEMPDIR_MUTANT_SPECS:
        with tempfile.TemporaryDirectory(prefix=f"proofdojo_{mutant_id}_") as td:
            td_path = Path(td)
            td_src = td_path / "src"
            shutil.copytree(
                src_dir,
                td_src,
                ignore=shutil.ignore_patterns("__pycache__", "*.pyc"),
            )
            td_golden = td_path / "golden_vectors.json"
            shutil.copy2(golden_src, td_golden)

            eng_file = td_src / "proofdojo" / "engine.py"
            orig_text = eng_file.read_text(encoding="utf-8")
            if needle not in orig_text:
                raise RuntimeError(f"Mutant {mutant_id} needle not found in engine.py: {needle!r}")
            mutated_text = orig_text.replace(needle, replacement, 1)
            eng_file.write_text(mutated_text, encoding="utf-8", newline="\n")

            env = dict(os.environ)
            env["PYTHONPATH"] = str(td_src)
            env["CUDA_VISIBLE_DEVICES"] = "-1"
            env["PYTHONUTF8"] = "1"
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-m",
                    "proofdojo.cli",
                    "verify-parity",
                    "--golden",
                    str(td_golden),
                ],
                cwd=str(td_path),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            combined = proc.stdout + proc.stderr
            caught = (proc.returncode != 0) and ("FAIL_PARITY_MISMATCH" in combined)
            status = "PASS_BUG_CAUGHT" if caught else "FAIL_SILENT_PASS_MIRAGE"
            results.append(
                {
                    "mutant_id": mutant_id,
                    "lab": lab_slug,
                    "returncode": proc.returncode,
                    "status": status,
                    "caught": caught,
                }
            )

    live_sha_after = _hash_live_repo_tree(root)
    live_unchanged = live_sha_before == live_sha_after
    caught_count = sum(1 for r in results if r["caught"])
    return {
        "schema": "proofdojo_tempdir_mutants.v1",
        "mutants_caught": caught_count,
        "mutants_total": len(results),
        "all_caught": caught_count == len(results),
        "live_repo_unchanged": live_unchanged,
        "live_sha256_before": live_sha_before,
        "live_sha256_after": live_sha_after,
        "mutants": results,
    }
