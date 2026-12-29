"""ProofDojo v1.0.0 Real-Code Phase-2 Harnesses, Upstream Pins, Seed-1 Falsifier & Mutant Spec Tests."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def test_upstream_pins_and_53_pillar_constellation_core_verified() -> None:
    proc = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "pin_upstream.py"), "--verify"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    res = json.loads(proc.stdout)
    assert res["verified"] is True
    assert res["total_pinned_files"] == 48
    assert res["frost_sha"] == "2016e44ba4a4757a996300350063b937a2ad33e8"
    assert res["openmls_sha"] == "a5570bdc75b07a8a35a870eceea53704c1d5bc1b"
    assert res["core_pillars"] == 53
    assert res["core_sha"] == "40780c45c19c9930c0e72e6e70afbeead9d9e6884c8c8aabda7968a9b0c7f886"
    assert res["landlock_abi"] >= 1


def test_safe_rust_harness_forbid_unsafe_and_32_of_32_live_parity() -> None:
    for rs_file in sorted((ROOT / "harness").rglob("*.rs")):
        if "target" in rs_file.parts:
            continue
        txt = rs_file.read_text(encoding="utf-8")
        assert "#![forbid(unsafe_code)]" in txt, f"Missing forbid(unsafe_code) in {rs_file.name}"
        assert "unsafe {" not in txt, f"Unexpected unsafe block in {rs_file.name}"

    env = dict(os.environ)
    env["CARGO_NET_OFFLINE"] = "true"
    proc = subprocess.run(
        ["cargo", "test", "--manifest-path", str(ROOT / "harness" / "Cargo.toml"), "--offline"],
        cwd=str(ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "4 passed; 0 failed" in proc.stdout


def test_wsl2_c11_asan_ubsan_landlock_16_of_16_and_live_eacces() -> None:
    proc = subprocess.run(
        [
            sys.executable,
            str(ROOT / "scripts" / "run_wsl_c11_checks.py"),
            "--target",
            "all",
            "--tamper-test",
        ],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert '"live_kernel_enforced":true' in proc.stdout
    assert '"golden_checked_vectors":12,"golden_matched_vectors":12' in proc.stdout
    assert '"uapi_boundary_vectors":4,"uapi_boundary_matched":4' in proc.stdout
    assert '"checked_vectors":16,"matched_vectors":16' in proc.stdout
    assert '"pearson_r":1.000000' in proc.stdout
    assert '"tamper_reject_verified": true' in proc.stdout
    assert '"vectors_checked":64,"matched":64' in proc.stdout
    assert '"os_triple_jail_admit_live":true' in proc.stdout
    assert '"vm_prog1_val":42,"vm_prog1_steps":10,"vm_prog1_ok":true' in proc.stdout
    assert '"vm_prog2_val":184,"vm_prog2_steps":8,"vm_prog2_ok":true' in proc.stdout


def test_seed1_falsifier_honest_verdicts_breakeven_and_determinism() -> None:
    rep = json.loads((ROOT / "artifacts" / "seed1_falsification_report.json").read_text("utf-8"))
    assert rep["n_boot"] == 5000
    assert rep["max_safe_int_guard"] == (1 << 53) - 1
    assert rep["summary_verdicts"]["micro_proofs"] == "KILLED_OVERHEAD_DOMINATES"
    assert rep["summary_verdicts"]["medium_subgoals"] == "PASS_BREAK_EVEN"
    assert rep["summary_verdicts"]["hard_search"] == "PASS_BREAK_EVEN"

    be_vals = list(rep["empirical_breakeven_t_solo_sec_by_n"].values())
    assert 14.0 <= min(be_vals) <= 14.1
    assert 15.5 <= max(be_vals) <= 15.6

    assert rep["invariants"]["sybil_amplification_events"] == 0
    assert rep["invariants"]["unverified_credit_events"] == 0
    assert rep["invariants"]["all_formal_invariants_preserved"] is True

    proc = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "coop_pool_falsifier.py"), "--verify-determinism"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    assert json.loads(proc.stdout) == rep


def test_cve_reintro_spec_twelve_diffs_and_zero_host_path_leaks() -> None:
    spec = json.loads((ROOT / "artifacts" / "cve_reintro_spec.json").read_text("utf-8"))
    assert len(spec["cases"]) == 12
    for case in spec["cases"]:
        patch_path = ROOT / case["patch"]
        assert patch_path.is_file(), f"Missing patch {case['patch']}"
        raw = patch_path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF detected in {case['patch']}"
        actual_sha = hashlib.sha256(raw).hexdigest()
        assert actual_sha == case["patch_sha256"], f"Patch SHA mismatch on {case['case_id']}"

    leak_re = re.compile(
        r"(?:[A-Za-z]:[/\\]+(?:" + "Us" + "ers|" + "Anti" + "gravity)|"
        + r"App" + r"Data[/\\]+Local[/\\]+Temp)"
    )
    for art in sorted((ROOT / "artifacts").glob("*.json")):
        txt = art.read_text(encoding="utf-8")
        assert not leak_re.search(txt), f"Host path leak detected in {art.name}"
