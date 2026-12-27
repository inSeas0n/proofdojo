"""Unit, CLI, BugInjection, Z3 Receipt, and Dual-TCB Tests for ProofDojo."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

from proofdojo.cli import main as cli_main
from proofdojo.engine import (
    CURRICULUM_DAG,
    LearnerState,
    MlsCommit,
    PartialShare,
    award_mastery,
    compute_zpd_frontier,
    find_invalid_signer,
    frost_aggregate_safe,
    mls_commit_safe,
    run_lab_exploit_demo,
)

ROOT = Path(__file__).resolve().parent.parent


def test_zpd_frontier_progression_and_fsrs_retention_gate() -> None:
    # Fresh learner sees only Lesson 1 (root).
    f0 = compute_zpd_frontier(LearnerState(), CURRICULUM_DAG)
    assert [n.slug for n in f0] == ["foundations-proof-kernel"]

    # Mastered Lesson 1 above 8500 bps unlocks OS Landlock and Crypto FROST (not MLS yet).
    f1 = compute_zpd_frontier(LearnerState((1,), {1: 9100}), CURRICULUM_DAG)
    assert [n.slug for n in f1] == ["os-landlock", "crypto-frost"]

    # Decayed retention (< 8500 bps) closes the ZPD frontier until review restores retention.
    f_decay = compute_zpd_frontier(LearnerState((1,), {1: 7900}), CURRICULUM_DAG)
    assert f_decay == []

    # Mastering 1, 2, 3 above floor unlocks Lesson 4 (MLS TreeKEM).
    f2 = compute_zpd_frontier(
        LearnerState((1, 2, 3), {1: 9200, 2: 8800, 3: 8700}), CURRICULUM_DAG
    )
    assert [n.slug for n in f2] == ["decent-mls"]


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


def test_all_three_bug_injection_exploit_demos_catch_bugs() -> None:
    for slug in ("os-landlock", "crypto-frost", "decent-mls"):
        res = run_lab_exploit_demo(slug)
        assert res["bug_caught"] is True, res


def test_cli_smoke_curriculum_and_labs(capsys) -> None:
    assert cli_main(["curriculum", "--mastered", "1", "--retention-bps", "9000"]) == 0
    out = json.loads(capsys.readouterr().out)
    assert [x["slug"] for x in out["zpd_frontier"]] == ["os-landlock", "crypto-frost"]

    for slug in ("os-landlock", "crypto-frost", "decent-mls"):
        assert cli_main(["lab", slug, "--demo-exploit"]) == 0
        lab_out = json.loads(capsys.readouterr().out)
        assert lab_out["exploit_demo"]["bug_caught"] is True


def test_z3_12_law_receipt_and_dual_tcb_audit() -> None:
    z3_receipt = json.loads((ROOT / "artifacts" / "z3_proofdojo_receipts.json").read_text("utf-8"))
    assert z3_receipt["all_passed"] is True
    assert z3_receipt["summary"]["laws_passed"] == 12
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
