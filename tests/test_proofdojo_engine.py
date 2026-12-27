"""Unit, CLI, BugInjection, Vendor Pin, Z3 Receipt, and Dual-TCB Tests for ProofDojo v0.2.0."""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from pathlib import Path

from proofdojo.cli import main as cli_main
from proofdojo.engine import (
    CURRICULUM_DAG,
    U32_MAX_LIMIT,
    LearnerState,
    MlsCommit,
    PartialShare,
    RegBounds32,
    award_mastery,
    bft_quorum_safe,
    bft_roster_stats,
    buggy_bft_quorum_safe,
    buggy_ebpf_alu32_access_safe,
    compute_zpd_frontier,
    ebpf_alu32_access_safe,
    find_invalid_signer,
    frost_aggregate_safe,
    mk_subquorum_splitbrain,
    mls_commit_safe,
    refine_signed_nonneg,
    run_lab_exploit_demo,
    u32_to_s32,
)

ROOT = Path(__file__).resolve().parent.parent
ALL_LAB_SLUGS = (
    "os-landlock",
    "crypto-frost",
    "decent-mls",
    "os-ebpf-alu32",
    "decent-bft-quorum",
)


def test_zpd_frontier_progression_and_fsrs_retention_gate() -> None:
    # Fresh learner sees only Lesson 1 (root).
    f0 = compute_zpd_frontier(LearnerState(), CURRICULUM_DAG)
    assert [n.slug for n in f0] == ["foundations-proof-kernel"]

    # Mastered Lesson 1 above 8500 bps unlocks OS Landlock and Crypto FROST (not rank-2 yet).
    f1 = compute_zpd_frontier(LearnerState((1,), {1: 9100}), CURRICULUM_DAG)
    assert [n.slug for n in f1] == ["os-landlock", "crypto-frost"]

    # Decayed retention (< 8500 bps) closes the ZPD frontier until review restores retention.
    f_decay = compute_zpd_frontier(LearnerState((1,), {1: 7900}), CURRICULUM_DAG)
    assert f_decay == []

    # Mastering 1, 2, 3 above floor unlocks Lessons 4 (MLS), 5 (eBPF ALU32), and 6 (BFT 3f+1).
    f2 = compute_zpd_frontier(
        LearnerState((1, 2, 3), {1: 9200, 2: 8800, 3: 8700}), CURRICULUM_DAG
    )
    assert [n.slug for n in f2] == ["decent-mls", "os-ebpf-alu32", "decent-bft-quorum"]


def test_mastery_non_bypass() -> None:
    assert award_mastery(True, True, 8500, 8500) is True
    assert award_mastery(False, True, 9999, 8500) is False
    assert award_mastery(True, False, 9999, 8500) is False
    assert award_mastery(True, True, 8499, 8500) is False


def test_frost_identifiable_abort_and_mls_bounds() -> None:
    shares = [PartialShare(1, True), PartialShare(2, False), PartialShare(3, True)]
    assert find_invalid_signer(shares) == 2
    assert frost_aggregate_safe(2, 3, shares, True, "fresh") is False

    bad_mls = MlsCommit(3, 4, 4, 7, True, True, True, True)  # nodeIdx 7 == 2*4-1 (OOB)
    assert mls_commit_safe(bad_mls) is False


def test_ebpf_alu32_refinement_and_bft_quorum_splitbrain() -> None:
    # Lab 4: CVE sign-extension confusion (0xFFFFFFFF == -1 in s32)
    cve_bounds = RegBounds32(U32_MAX_LIMIT, U32_MAX_LIMIT, -1, -1)
    assert u32_to_s32(U32_MAX_LIMIT) == -1
    assert ebpf_alu32_access_safe(cve_bounds, 0, 64) is False
    assert buggy_ebpf_alu32_access_safe(cve_bounds, 0, 64) is True

    refined = refine_signed_nonneg(RegBounds32(0, U32_MAX_LIMIT, -128, 31))
    assert refined == RegBounds32(0, 2147483647, 0, 31)
    assert ebpf_alu32_access_safe(RegBounds32(0, 31, 0, 31), 8, 64) is True

    # Lab 5: BFT 3f+1 quorum intersection vs q = 2f split-brain
    assert bft_quorum_safe(4, 1, 3, 3) is True
    assert bft_quorum_safe(4, 1, 2, 2) is False
    assert buggy_bft_quorum_safe(4, 1, 2, 2) is True
    for f in (1, 2, 3):
        stats = bft_roster_stats(mk_subquorum_splitbrain(f))
        assert stats["n"] == 3 * f + 1
        assert stats["byz"] == f
        assert stats["q1"] == 2 * f
        assert stats["q2"] == 2 * f
        assert stats["honest_overlap"] == 0


def test_all_five_bug_injection_exploit_demos_catch_bugs() -> None:
    for slug in ALL_LAB_SLUGS:
        res = run_lab_exploit_demo(slug)
        assert res["bug_caught"] is True, res


def test_cli_smoke_curriculum_and_labs(capsys) -> None:
    assert cli_main(["curriculum", "--mastered", "1", "--retention-bps", "9000"]) == 0
    out = json.loads(capsys.readouterr().out)
    assert [x["slug"] for x in out["zpd_frontier"]] == ["os-landlock", "crypto-frost"]

    for slug in ALL_LAB_SLUGS:
        assert cli_main(["lab", slug, "--demo-exploit"]) == 0
        lab_out = json.loads(capsys.readouterr().out)
        assert lab_out["exploit_demo"]["bug_caught"] is True


def test_constellation_core_pin_matches_vendored_file() -> None:
    pin = json.loads((ROOT / "artifacts" / "constellation_core_pin.json").read_text("utf-8"))
    vendor_path = ROOT / pin["vendored_path"]
    raw = vendor_path.read_bytes()
    assert b"\r\n" not in raw, "Vendored ConstellationCoreSingle.lean must be LF-only"
    assert len(raw) == pin["bytes"]
    assert hashlib.sha256(raw).hexdigest() == pin["sha256"]


def test_z3_14_law_receipt_and_dual_tcb_audit() -> None:
    z3_receipt = json.loads((ROOT / "artifacts" / "z3_proofdojo_receipts.json").read_text("utf-8"))
    assert z3_receipt["all_passed"] is True
    assert z3_receipt["summary"]["laws_passed"] == 14
    assert z3_receipt["summary"]["guards_necessary"] == z3_receipt["summary"]["guards_total"]
    assert z3_receipt["summary"]["implies_used"] == 0

    proc = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "trust_audit.py"), "--self-test", "--root", str(ROOT)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    tcb = json.loads(proc.stdout)
    assert tcb["passed"] is True
    assert tcb["anti_goodhart_vendor_excluded"] is True
    assert 0 < tcb["beta_audit_ex_vendor_pct"] <= 5.0
