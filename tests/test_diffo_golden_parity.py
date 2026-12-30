#!/usr/bin/env python3
"""C3/A Diffo Golden-Vector Parity & Tampered-Mutant Controls for ProofDojo."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

from proofdojo.engine import verify_golden_parity

ROOT = Path(__file__).resolve().parent.parent
GOLDEN = ROOT / "artifacts" / "golden_vectors.json"


def test_c3a_diffo_live_golden_parity() -> None:
    """All >= 210 Lean-emitted WireJson.Golden vectors must match Python engine with r = 1.0."""
    report = verify_golden_parity(GOLDEN)
    assert report["total_vectors"] >= 210
    assert report["mismatch_count"] == 0, report["mismatches"]
    assert report["pearson_r"] == 1.0
    assert report["passed"] is True

    # Ensure every mission pillar & all labs in golden_vectors.json have both accept and reject rows.
    rows = json.loads(GOLDEN.read_text(encoding="utf-8"))
    by_label: dict[str, set[bool]] = {}
    for row in rows:
        by_label.setdefault(row["label"], set()).add(bool(row["expected"]))
    for expected_label in (
        "pedagogy_mastery",
        "pedagogy_zpd",
        "os_landlock",
        "crypto_frost",
        "decent_mls",
        "os_ebpf_alu32",
        "decent_bft_quorum",
        "os_realm_wasi",
        "decent_c2sp_peerdas",
        "learning_rlvr_zpd",
        "veriworld_control",
        "decent_coop_pool",
        "cert_mpc_cdt",
        "real_code_cve_session",
        "real_code_cve_pillars",
        "pcek_v1_cases",
        "pcek_bundle",
        "pcek_vm_cases",
        "pcek_merkle_ed25519",
        "pcek_triplejail_palomar8",
        "pqc_attest_cases",
    ):
        assert by_label.get(expected_label) == {True, False}, f"Missing accept/reject on {expected_label}"


def test_c3a_diffo_tampered_mutant_fails_closed(tmp_path: Path) -> None:
    """Hard-negative mutant: flipping any expected verdict MUST exit non-zero with FAIL_PARITY_MISMATCH."""
    rows = json.loads(GOLDEN.read_text(encoding="utf-8"))
    rows[0]["expected"] = not bool(rows[0]["expected"])
    tampered = tmp_path / "tampered_golden_vectors.json"
    tampered.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8", newline="\n")

    env = dict(os.environ)
    env["PROOFDOJO_GOLDEN_JSON"] = str(tampered)
    env["PYTHONPATH"] = str(ROOT / "src")
    proc = subprocess.run(
        [sys.executable, "-m", "proofdojo.cli", "verify-parity"],
        cwd=str(ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode != 0
    assert "FAIL_PARITY_MISMATCH" in (proc.stdout + proc.stderr)
