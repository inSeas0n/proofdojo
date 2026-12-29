"""ProofDojo Core Teaching, Learning & 6-Pillar Security Lab Engine (v0.4.0).

Bit-exact pure-Python executable mirror of the Pure-Init Lean 4.37.0 ProofDojo
kernel (Pedagogy/ZPD/Mastery + OS Landlock + RFC 9591 FROST + RFC 9420 MLS TreeKEM
+ Linux eBPF ALU32 + BFT 3f+1 Quorum + GAR & Reflected Fenchel-Young + VeriEpoch
Confidential Realm/WASI + C2SP/PeerDAS + Anytime-Valid e-Process RLVR/Q-Matrix ZPD
+ VeriWorldControl Six-Pillar Synthesis), verified under C3/A Diffo parity
(`r = 1.0`, 0 mismatches) against Lean-emitted `artifacts/golden_vectors.json`
and `artifacts/gar_fy_golden_vectors.json`.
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
}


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
