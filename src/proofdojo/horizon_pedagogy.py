"""Horizon II-V Pedagogical Engines for ProofDojo v1.2.0.

Pure Python stdlib-only (zero external dependencies, exact rational arithmetic via
`fractions.Fraction`, strictly deterministic LF-only outputs):
  1. Fail-closed Wall-W4 Embargo & Split Isolation Firewall (`ACADEMY_OPEN` only).
  2. KST Outer-Fringe + Non-Starving ZPDES Mastery Scheduler + Exact-Rational
     Anytime-Valid `e`-Value Stopping (Ville's inequality + anti-peek/unkilled-mutant cap).
  3. `Lakatos-Synth` Exact-Integer `L1 = 1` Contrastive Counterexample Grader
     (zero proof-term leakage).
"""

from __future__ import annotations

import json
from collections.abc import Callable, Mapping, Sequence
from collections.abc import Set as AbstractSet
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

DEFAULT_EMBARGOED_REPOS: frozenset[str] = frozenset(
    {
        "biscuit-codecert",
        "nostr-codecert",
        "quinn-codecert",
        "rbpf-codecert",
    }
)
ALLOWED_SPLITS: frozenset[str] = frozenset({"ACADEMY_OPEN"})
FORBIDDEN_SPLITS: frozenset[str] = frozenset(
    {
        "HOLDOUT_EVAL",
        "PRIVATE_HOLDOUT",
        "EMBARGOED",
    }
)
EMBARGO_LEDGER_STATUS = "T2_EMBARGOED_COORDINATED_DISCLOSURE"


@dataclass(frozen=True)
class KnowledgeItem:
    """Curriculum knowledge item with prerequisite IDs and firewall metadata."""

    item_id: str
    prerequisites: tuple[str, ...] = ()
    split: str = "ACADEMY_OPEN"
    repo: str = "proofdojo"
    difficulty_weight: int = 1
    tags: tuple[str, ...] = ()


@dataclass(frozen=True)
class AttemptRecord:
    """Single learner attempt record for exact-rational e-value and ZPDES updates."""

    item_id: str
    passed: bool
    peeked: bool = False
    mutants_killed: int = 1
    mutants_total: int = 1


def load_embargoed_repos(ledger_path: Path | None = None) -> frozenset[str]:
    """Return embargoed repo slugs unioned with DEFAULT_EMBARGOED_REPOS (fail-closed offline)."""
    repos: set[str] = {r.strip().lower() for r in DEFAULT_EMBARGOED_REPOS}
    if ledger_path is not None:
        path = Path(ledger_path)
        if path.is_file():
            data = json.loads(path.read_text(encoding="utf-8"))
            raw_rows = data.get("repos") if isinstance(data, Mapping) else None
            if isinstance(raw_rows, list):
                for row in raw_rows:
                    if not isinstance(row, Mapping):
                        continue
                    name = str(row.get("name") or "").strip().lower()
                    if not name:
                        continue
                    status = str(row.get("status") or "").strip()
                    if (
                        status == EMBARGO_LEDGER_STATUS
                        or row.get("embargoed") is True
                        or row.get("allow_public_release") is False
                    ):
                        repos.add(name)
    return frozenset(repos)


def _extract_item_mapping(item: Mapping[str, Any] | KnowledgeItem) -> dict[str, Any]:
    if isinstance(item, KnowledgeItem):
        return {
            "item_id": item.item_id,
            "prerequisites": item.prerequisites,
            "split": item.split,
            "repo": item.repo,
            "difficulty_weight": item.difficulty_weight,
            "tags": item.tags,
        }
    if isinstance(item, Mapping):
        return dict(item)
    raise TypeError(f"Expected Mapping or KnowledgeItem, got {type(item).__name__}")


def check_item_firewall(
    item: Mapping[str, Any] | KnowledgeItem,
    embargoed_repos: AbstractSet[str] = DEFAULT_EMBARGOED_REPOS,
) -> tuple[bool, str]:
    """Fail-closed Wall-W4 embargo & ACADEMY_OPEN split-isolation firewall."""
    data = _extract_item_mapping(item)

    raw_split = data.get("split")
    if not isinstance(raw_split, str) or not raw_split.strip():
        return False, "missing_or_invalid_split"
    split = raw_split.strip()
    if split not in ALLOWED_SPLITS:
        if split in FORBIDDEN_SPLITS:
            return False, f"forbidden_split:{split}"
        return False, f"unrecognized_split:{split}"

    if data.get("open_record_safe") is False:
        return False, "open_record_safe_false"
    if data.get("embargoed") is True or data.get("allow_public_release") is False:
        return False, "explicitly_embargoed"

    status = str(data.get("status") or "").strip()
    if status == EMBARGO_LEDGER_STATUS or "EMBARGO" in status.upper():
        return False, f"forbidden_status:{status}"

    embargoed_lower = sorted({str(r).strip().lower() for r in embargoed_repos if str(r).strip()})
    candidates: list[str] = []
    for key in ("repo", "source_repo", "slug", "item_id", "lab_slug"):
        val = data.get(key)
        if isinstance(val, str) and val.strip():
            candidates.append(val.strip().lower())
    raw_tags = data.get("tags")
    if isinstance(raw_tags, str) and raw_tags.strip():
        candidates.append(raw_tags.strip().lower())
    elif isinstance(raw_tags, (list, tuple, set, frozenset)):
        for t in raw_tags:
            if isinstance(t, str) and t.strip():
                candidates.append(t.strip().lower())

    for cand in candidates:
        for emb in embargoed_lower:
            if cand == emb or emb in cand:
                return False, f"embargoed_repo:{emb}"

    return True, "admitted"


def compute_kst_outer_fringe(
    items: Sequence[KnowledgeItem],
    mastered_ids: AbstractSet[str],
    embargoed_repos: AbstractSet[str] = DEFAULT_EMBARGOED_REPOS,
    *,
    raise_on_violation: bool = False,
) -> list[KnowledgeItem]:
    """Compute the KST outer fringe strictly over firewall-admitted ACADEMY_OPEN items."""
    admitted: list[KnowledgeItem] = []
    blocked_ids: set[str] = set()
    for item in items:
        ok, reason = check_item_firewall(item, embargoed_repos=embargoed_repos)
        if not ok:
            if raise_on_violation:
                raise ValueError(f"Firewall rejected item {item.item_id!r}: {reason}")
            blocked_ids.add(item.item_id)
            continue
        admitted.append(item)

    valid_mastered = {mid for mid in mastered_ids if mid not in blocked_ids}
    fringe = [
        item
        for item in admitted
        if item.item_id not in valid_mastered
        and all(prereq in valid_mastered for prereq in item.prerequisites)
    ]
    fringe.sort(key=lambda it: it.item_id)
    return fringe


def update_e_value(
    current_e: Fraction,
    attempt: AttemptRecord,
    p0: Fraction = Fraction(1, 2),
    p1: Fraction = Fraction(4, 5),
) -> Fraction:
    """Exact-rational likelihood-ratio e-process update with anti-hint-gaming credit cap.

    Under H0 (guessing rate p0), E_H0[multiplier] <= 1 (exact martingale on genuine
    attempts, supermartingale on peeked/unkilled-mutant attempts), so Ville's inequality
    guarantees P_H0(exists t: e_t >= 1/alpha) <= alpha at all stopping times.
    """
    if not isinstance(current_e, Fraction):
        current_e = Fraction(current_e)
    if not isinstance(p0, Fraction):
        p0 = Fraction(p0)
    if not isinstance(p1, Fraction):
        p1 = Fraction(p1)
    if current_e < Fraction(0):
        raise ValueError(f"current_e must be >= 0, got {current_e}")
    if not (Fraction(0) < p0 < p1 < Fraction(1)):
        raise ValueError(f"Require 0 < p0 < p1 < 1, got p0={p0}, p1={p1}")
    if attempt.mutants_total < 0 or attempt.mutants_killed < 0:
        raise ValueError("mutant counts must be non-negative")
    if attempt.mutants_killed > attempt.mutants_total:
        raise ValueError("mutants_killed cannot exceed mutants_total")

    if not attempt.passed:
        fail_mult = (Fraction(1) - p1) / (Fraction(1) - p0)
        return current_e * fail_mult

    mutants_ok = (attempt.mutants_total > 0) and (attempt.mutants_killed == attempt.mutants_total)
    if attempt.peeked or not mutants_ok:
        return current_e

    pass_mult = p1 / p0
    return current_e * pass_mult


def is_mastered_e_value(e_val: Fraction, alpha: Fraction = Fraction(1, 20)) -> bool:
    """Anytime-valid Ville mastery stopping predicate: e_val >= 1 / alpha."""
    if not isinstance(e_val, Fraction):
        e_val = Fraction(e_val)
    if not isinstance(alpha, Fraction):
        alpha = Fraction(alpha)
    if not (Fraction(0) < alpha <= Fraction(1)):
        raise ValueError(f"alpha must be in (0, 1], got {alpha}")
    return e_val >= (Fraction(1, 1) / alpha)


def _is_genuine_pass(attempt: AttemptRecord) -> bool:
    return (
        bool(attempt.passed)
        and (not attempt.peeked)
        and (attempt.mutants_total > 0)
        and (attempt.mutants_killed == attempt.mutants_total)
    )


def _compute_learning_progress(attempts: Sequence[AttemptRecord]) -> Fraction:
    """Exact-rational ZPDES learning-progress score in [0, 1]."""
    if not attempts:
        return Fraction(1, 2)
    window = attempts[-6:]
    if len(window) == 1:
        return Fraction(1, 2) if _is_genuine_pass(window[0]) else Fraction(1, 4)
    mid = len(window) // 2
    older = window[:mid]
    newer = window[mid:]
    old_rate = Fraction(sum(1 for a in older if _is_genuine_pass(a)), len(older))
    new_rate = Fraction(sum(1 for a in newer if _is_genuine_pass(a)), len(newer))
    return abs(new_rate - old_rate)


def schedule_zpdes_next(
    items: Sequence[KnowledgeItem],
    mastered_ids: AbstractSet[str],
    history_attempts: Sequence[AttemptRecord],
    *,
    exploration_floor: Fraction = Fraction(1, 10),
    alpha: Fraction = Fraction(1, 20),
    p0: Fraction = Fraction(1, 2),
    p1: Fraction = Fraction(4, 5),
    embargoed_repos: AbstractSet[str] = DEFAULT_EMBARGOED_REPOS,
) -> dict[str, Any]:
    """Deterministic non-starving ZPDES selector over the firewall-filtered KST outer fringe.

    Every admissible outer-fringe item receives strictly positive exact-rational weight
    `w_i = (lp_i + exploration_floor) / sum_j (lp_j + exploration_floor) > 0`.
    Weighted-deficit fair scheduling `deficit_i = w_i * (T_fringe + 1) - n_i` guarantees
    zero starvation: every outer-fringe item is selected within bounded steps while
    allocating proportionally more rounds to higher learning-progress items.
    """
    if not isinstance(exploration_floor, Fraction):
        exploration_floor = Fraction(exploration_floor)
    if exploration_floor <= Fraction(0):
        raise ValueError(f"exploration_floor must be > 0, got {exploration_floor}")
    if not isinstance(alpha, Fraction):
        alpha = Fraction(alpha)
    if not (Fraction(0) < alpha <= Fraction(1)):
        raise ValueError(f"alpha must be in (0, 1], got {alpha}")

    admitted_items: list[KnowledgeItem] = []
    firewall_blocked: list[dict[str, str]] = []
    blocked_ids: set[str] = set()

    for item in items:
        ok, reason = check_item_firewall(item, embargoed_repos=embargoed_repos)
        if not ok:
            blocked_ids.add(item.item_id)
            firewall_blocked.append(
                {
                    "item_id": item.item_id,
                    "split": item.split,
                    "repo": item.repo,
                    "reason": reason,
                }
            )
        else:
            admitted_items.append(item)

    firewall_blocked.sort(key=lambda row: row["item_id"])
    admitted_ids = {item.item_id for item in admitted_items}

    # Replay history attempts strictly on admitted items
    e_values: dict[str, Fraction] = {iid: Fraction(1, 1) for iid in admitted_ids}
    per_item_attempts: dict[str, list[AttemptRecord]] = {iid: [] for iid in admitted_ids}
    last_seen_step: dict[str, int] = {iid: -1 for iid in admitted_ids}

    for step_idx, att in enumerate(history_attempts):
        if att.item_id not in admitted_ids:
            continue
        e_values[att.item_id] = update_e_value(e_values[att.item_id], att, p0=p0, p1=p1)
        per_item_attempts[att.item_id].append(att)
        last_seen_step[att.item_id] = step_idx

    fringe = compute_kst_outer_fringe(
        admitted_items,
        mastered_ids=mastered_ids,
        embargoed_repos=embargoed_repos,
    )

    if not fringe:
        return {
            "schema": "proofdojo.zpd_schedule.v1",
            "exploration_floor": str(exploration_floor),
            "alpha": str(alpha),
            "outer_fringe_ids": [],
            "next_item_id": None,
            "candidates": [],
            "e_values": {iid: str(e_values[iid]) for iid in sorted(e_values)},
            "firewall_blocked": firewall_blocked,
            "firewall_blocked_count": len(firewall_blocked),
        }

    lp_scores: dict[str, Fraction] = {}
    raw_weights: dict[str, Fraction] = {}
    for item in fringe:
        lp = _compute_learning_progress(per_item_attempts[item.item_id])
        lp_scores[item.item_id] = lp
        raw_weights[item.item_id] = lp + exploration_floor

    total_raw = sum(raw_weights.values(), Fraction(0))
    prob_weights = {iid: raw_weights[iid] / total_raw for iid in raw_weights}
    fringe_total_attempts = sum(len(per_item_attempts[item.item_id]) for item in fringe)

    deficits: dict[str, Fraction] = {}
    for item in fringe:
        n_i = len(per_item_attempts[item.item_id])
        deficits[item.item_id] = prob_weights[item.item_id] * Fraction(fringe_total_attempts + 1) - Fraction(n_i)

    ranked = sorted(
        fringe,
        key=lambda it: (
            -deficits[it.item_id],
            -prob_weights[it.item_id],
            last_seen_step[it.item_id],
            it.difficulty_weight,
            it.item_id,
        ),
    )

    candidates: list[dict[str, Any]] = []
    for item in ranked:
        iid = item.item_id
        ev = e_values[iid]
        wt = prob_weights[iid]
        df = deficits[iid]
        candidates.append(
            {
                "item_id": iid,
                "split": item.split,
                "repo": item.repo,
                "difficulty_weight": item.difficulty_weight,
                "attempt_count": len(per_item_attempts[iid]),
                "last_seen_step": last_seen_step[iid],
                "e_value": str(ev),
                "e_value_num": ev.numerator,
                "e_value_den": ev.denominator,
                "e_mastered": is_mastered_e_value(ev, alpha=alpha),
                "learning_progress": str(lp_scores[iid]),
                "weight": str(wt),
                "weight_num": wt.numerator,
                "weight_den": wt.denominator,
                "priority": str(df),
                "priority_num": df.numerator,
                "priority_den": df.denominator,
            }
        )

    return {
        "schema": "proofdojo.zpd_schedule.v1",
        "exploration_floor": str(exploration_floor),
        "alpha": str(alpha),
        "outer_fringe_ids": [item.item_id for item in fringe],
        "next_item_id": ranked[0].item_id,
        "candidates": candidates,
        "e_values": {iid: str(e_values[iid]) for iid in sorted(e_values)},
        "firewall_blocked": firewall_blocked,
        "firewall_blocked_count": len(firewall_blocked),
    }


def grade_lakatos_contrastive(
    candidate_invariant: Callable[[tuple[int, ...]], bool],
    ground_truth_spec: Callable[[tuple[int, ...]], bool],
    witness: tuple[int, ...],
    *,
    domain_bounds: Sequence[tuple[int, int]] | None = None,
) -> dict[str, Any]:
    """Lakatos-Synth exact-integer L1=1 contrastive counterexample grader (zero proof-term leak)."""
    if not isinstance(witness, tuple) or len(witness) == 0:
        raise ValueError("witness must be a non-empty tuple of ints")
    for idx, val in enumerate(witness):
        if isinstance(val, bool) or not isinstance(val, int):
            raise TypeError(f"witness[{idx}] must be int, got {type(val).__name__}")

    if domain_bounds is not None:
        if len(domain_bounds) != len(witness):
            raise ValueError(
                f"domain_bounds length {len(domain_bounds)} != witness length {len(witness)}"
            )
        for idx, (lo, hi) in enumerate(domain_bounds):
            if isinstance(lo, bool) or isinstance(hi, bool) or not isinstance(lo, int) or not isinstance(hi, int):
                raise TypeError(f"domain_bounds[{idx}] bounds must be ints")
            if lo > hi:
                raise ValueError(f"domain_bounds[{idx}] invalid interval [{lo}, {hi}]")
            if not (lo <= witness[idx] <= hi):
                raise ValueError(f"witness[{idx}]={witness[idx]} outside bounds [{lo}, {hi}]")

    cand_w = bool(candidate_invariant(witness))
    truth_w = bool(ground_truth_spec(witness))
    if cand_w == truth_w:
        return {
            "is_counterexample": False,
            "matched_boundary": False,
            "l1_distance": 0,
            "witness": list(witness),
            "candidate_on_witness": cand_w,
            "truth_on_witness": truth_w,
            "contrastive_neighbor": None,
            "changed_coordinate": None,
            "delta": 0,
            "diagnostic_hint": (
                "Witness already agrees with the ground-truth specification; "
                "provide a failing counterexample witness."
            ),
            "leaks_proof_term": False,
        }

    spec_boundary_match: tuple[tuple[int, ...], int, int, bool, bool] | None = None
    cand_boundary_match: tuple[tuple[int, ...], int, int, bool, bool] | None = None

    for coord in range(len(witness)):
        for delta in (-1, 1):
            new_val = witness[coord] + delta
            if domain_bounds is not None:
                lo, hi = domain_bounds[coord]
                if not (lo <= new_val <= hi):
                    continue
            neighbor = witness[:coord] + (new_val,) + witness[coord + 1 :]
            cand_n = bool(candidate_invariant(neighbor))
            truth_n = bool(ground_truth_spec(neighbor))
            if cand_n == truth_n:
                if truth_n != truth_w and spec_boundary_match is None:
                    spec_boundary_match = (neighbor, coord, delta, cand_n, truth_n)
                elif cand_boundary_match is None:
                    cand_boundary_match = (neighbor, coord, delta, cand_n, truth_n)

    chosen = spec_boundary_match or cand_boundary_match
    if chosen is None:
        return {
            "is_counterexample": True,
            "matched_boundary": False,
            "l1_distance": None,
            "witness": list(witness),
            "candidate_on_witness": cand_w,
            "truth_on_witness": truth_w,
            "contrastive_neighbor": None,
            "changed_coordinate": None,
            "delta": None,
            "diagnostic_hint": (
                "Witness is an interior counterexample with no L1=1 agreement neighbor; "
                "tighten one coordinate toward the boundary."
            ),
            "leaks_proof_term": False,
        }

    neighbor, coord, delta, cand_n, truth_n = chosen
    l1_dist = sum(abs(a - b) for a, b in zip(witness, neighbor, strict=True))
    err_kind = "false positive" if cand_w else "false negative"
    hint = (
        f"Contrastive L1={l1_dist} boundary at coordinate {coord} (delta={delta:+d}): "
        f"witness {list(witness)} is a {err_kind}, while neighbor {list(neighbor)} "
        f"restores specification agreement."
    )
    return {
        "is_counterexample": True,
        "matched_boundary": True,
        "l1_distance": l1_dist,
        "witness": list(witness),
        "candidate_on_witness": cand_w,
        "truth_on_witness": truth_w,
        "contrastive_neighbor": list(neighbor),
        "candidate_on_neighbor": cand_n,
        "truth_on_neighbor": truth_n,
        "changed_coordinate": coord,
        "delta": delta,
        "diagnostic_hint": hint,
        "leaks_proof_term": False,
    }
