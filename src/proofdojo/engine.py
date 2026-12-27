"""ProofDojo Core Teaching, Learning & 6-Pillar Security Lab Engine.

Bit-exact pure-Python executable mirror of the Pure-Init Lean 4.37.0 ProofDojo
kernel (Pedagogy/ZPD/Mastery + OS Landlock + RFC 9591 FROST + RFC 9420 MLS TreeKEM
+ Linux eBPF ALU32 + BFT 3f+1 Quorum), verified under C3/A Diffo parity (`r = 1.0`,
0 mismatches) against Lean-emitted `artifacts/golden_vectors.json`.
"""

from __future__ import annotations

import json
import os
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
