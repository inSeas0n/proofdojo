"""ProofDojo v1.0.0 Pillar 53 4-Way Parity, m13..m18 Mutants, Live .wasm & Chrome CDP Tests."""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

from proofdojo.engine import (
    PcekBundle,
    PcekOsSandboxState,
    PcekTeachingGateState,
    canonical_pcek_bundle,
    pcek_bundle_admit,
    pcek_effective_cap_mask,
    pcek_fsrs_lapse_stability_bps,
    pcek_fsrs_next_stability_bps,
    pcek_teaching_credit,
)

ROOT = Path(__file__).resolve().parent.parent


def test_pcek_pillar53_vendor_pin_and_dual_tcb_under_5pct() -> None:
    pin = json.loads((ROOT / "artifacts" / "constellation_core_pin.json").read_text("utf-8"))
    assert pin["version"] == "4.1.0"
    assert pin["tag"] == "v4.1.0"
    assert pin["source_commit"] == "7e181410cd5c1fbc7593efaebffc550bdf40d2a5"
    assert pin["pillars_count"] == 53
    assert pin["bytes"] == 1862491
    assert pin["sha256"] == "fb5c407b738ab9291078619e7762ac58ad79c81db5e910fa3162d0876b3927f8"
    assert "ConstellationCore.ProofCarryingExecKernel" in pin["pillars_consumed"]

    vendor_raw = (ROOT / pin["vendored_path"]).read_bytes()
    assert b"\r\n" not in vendor_raw
    assert len(vendor_raw) == pin["bytes"]
    assert hashlib.sha256(vendor_raw).hexdigest() == pin["sha256"]

    proc = subprocess.run(
        [sys.executable, "-B", str(ROOT / "scripts" / "trust_audit.py"), "--self-test", "--root", str(ROOT)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    tcb = json.loads(proc.stdout)
    assert tcb["passed"] is True
    assert tcb["tier1_spec_loc"] <= 371
    assert tcb["beta_audit_ex_vendor_pct"] <= 5.0


def test_pcek_engine_accept_and_reject_cases_diffo_check4() -> None:
    canon = canonical_pcek_bundle()
    accept_cases = [
        ("canonical_bundle", pcek_bundle_admit(canon)),
        ("cap_attenuation_0x0f_0x07", pcek_effective_cap_mask(0x0F, 0x07) == 0x07),
        ("fsrs_next_1200_7000_18000", pcek_fsrs_next_stability_bps(1200, 7000, 18000) == 1849),
        ("fsrs_lapse_1000_3000", pcek_fsrs_lapse_stability_bps(1000, 3000) == 300),
        ("teaching_credit_unlocked", pcek_teaching_credit(canon.teaching) == 15),
    ]
    for name, ok in accept_cases:
        assert ok is True, f"accept_case failed: {name}"

    unsealed = PcekBundle(
        os=PcekOsSandboxState(7, 7, 5, 5, True, True, True, True),
        crypto=canon.crypto,
        tlog=canon.tlog,
        learning=canon.learning,
        teaching=canon.teaching,
        oss=canon.oss,
    )
    no_ce = PcekTeachingGateState(
        False, 104_729, 1, 2, False, 1, 3, 7200, 5000, 8500, 15, 20
    )
    reject_cases = [
        ("os_unsealed_0x7", pcek_bundle_admit(unsealed)),
        ("teaching_credit_locked_before_ce", pcek_teaching_credit(no_ce) > 0),
    ]
    for name, ok in reject_cases:
        assert ok is False, f"reject_case unexpectedly accepted: {name}"


def test_pcek_4way_parity_receipt_and_live_check() -> None:
    receipt = json.loads(
        (ROOT / "artifacts" / "pcek_4way_parity_receipt.json").read_text("utf-8")
    )
    assert receipt["passed"] is True
    assert receipt["pearson_r"] == 1.0
    assert receipt["mismatch_count"] == 0
    assert receipt["v1_cases_matched_4way"] == 8
    assert receipt["bundle_cases_matched_4runtime"] == 16
    assert len(receipt["accept_cases"]) == 4
    assert len(receipt["reject_cases"]) == 4
    assert receipt["diffo_check7_mutation_control"]["token"] == "FAIL_PARITY_MISMATCH"
    assert receipt["wsl2_c11_sandbox"]["memfd_seals_0xf_ok"] is True
    assert receipt["wsl2_c11_sandbox"]["socket_denied_eperm"] is True
    assert receipt["wasm_runtime"]["bytes"] == 43539

    proc = subprocess.run(
        [sys.executable, "-B", str(ROOT / "scripts" / "verify_pcek_4way_parity.py"), "--check"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


def test_pcek_m13_to_m18_mutants_patches_and_live_check() -> None:
    receipt = json.loads((ROOT / "artifacts" / "pcek_mutant_receipt.json").read_text("utf-8"))
    assert receipt["passed"] is True
    assert receipt["mutants_caught"] == 6
    assert receipt["mutants_total"] == 6
    assert receipt["live_repo_unchanged"] is True

    has_git = (ROOT / ".git").exists()
    for case in receipt["cases"]:
        patch_path = ROOT / case["patch"]
        assert patch_path.is_file(), f"Missing patch {case['patch']}"
        raw = patch_path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF detected in {case['patch']}"
        assert hashlib.sha256(raw).hexdigest() == case["patch_sha256"]
        assert case["status"] == "PASS_BUG_CAUGHT"
        if has_git:
            chk = subprocess.run(
                ["git", "apply", "--check", str(patch_path)],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            assert chk.returncode == 0, f"git apply --check failed on {case['patch']}: {chk.stderr}"

    proc = subprocess.run(
        [sys.executable, "-B", str(ROOT / "scripts" / "run_pcek_mutants.py"), "--check"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


def test_embedded_wasm_sync_and_chrome_cdp_live_qa() -> None:
    embed_chk = subprocess.run(
        [sys.executable, "-B", str(ROOT / "scripts" / "embed_pcek_wasm.py"), "--check"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert embed_chk.returncode == 0, embed_chk.stdout + embed_chk.stderr
    embed_meta = json.loads(embed_chk.stdout)
    assert embed_meta["synced"] is True
    assert embed_meta["wasm_bytes"] == 43539

    html_txt = (ROOT / "assets" / "proofdojo_interactive_lab.html").read_text("utf-8")
    assert not re.search(r"https?://", html_txt, flags=re.IGNORECASE)

    qa_receipt = json.loads((ROOT / "artifacts" / "chrome_qa_receipt.json").read_text("utf-8"))
    assert qa_receipt["passed"] is True
    assert qa_receipt["matrix"] == "6/6"
    assert qa_receipt["external_http_urls"] == 0
    assert qa_receipt["external_network_requests"] == 0
    assert qa_receipt["console_errors"] == 0
    assert qa_receipt["page_errors"] == 0
    assert qa_receipt["wasm_live_verified"] is True
    assert qa_receipt["wasm_audit"]["teaching_credit_before_ce"] == 0
    assert qa_receipt["wasm_audit"]["teaching_credit_after_ce"] == 15
    assert qa_receipt["wasm_audit"]["scenarios_passed"] == 16

    cdp_chk = subprocess.run(
        ["node", str(ROOT / "scripts" / "qa_workbench_cdp.mjs"), "--check"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert cdp_chk.returncode == 0, cdp_chk.stdout + cdp_chk.stderr


def test_zero_host_path_volatile_or_internal_wave_leaks_in_receipts() -> None:
    host_re = re.compile(
        r"(?:[A-Za-z]:[/\\]+(?:" + "Us" + "ers|" + "Anti" + "gravity)|"
        + r"App" + r"Data[/\\]+Local[/\\]+Temp)"
    )
    wave_re = re.compile(r"\bw94\b", flags=re.IGNORECASE)
    volatile_keys = {"generated_utc", "duration_ms", "repos_root"}

    for rel in (
        "artifacts/constellation_core_pin.json",
        "artifacts/pcek_4way_parity_receipt.json",
        "artifacts/pcek_mutant_receipt.json",
        "artifacts/chrome_qa_receipt.json",
    ):
        txt = (ROOT / rel).read_text(encoding="utf-8")
        assert not host_re.search(txt), f"Host path leak in {rel}"
        assert not wave_re.search(txt), f"Internal wave tag leak in {rel}"
        obj = json.loads(txt)
        for bad_k in volatile_keys:
            assert bad_k not in obj, f"Volatile key {bad_k} present in {rel}"
