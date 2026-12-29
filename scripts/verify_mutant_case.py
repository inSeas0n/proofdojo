#!/usr/bin/env python3
"""Unified isolated-TempDir mutant verifier invoked by `rc trust-audit cve-reintro`.

Supports C11 GAR/FY (m01..m04), C11 WSL2 Landlock (m05..m06), Safe Rust real-code
upstream FROST/OpenMLS (m07..m08), and Python/Lean engine invariants (m09..m12).
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
from pathlib import Path


def run_case(root: Path, case_id: str, token: str) -> int:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(root / "src")
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["PYTHONUTF8"] = "1"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"

    if case_id in ("M01", "M02", "M03", "M04"):
        res = subprocess.run(
            [
                sys.executable,
                "-B",
                str(root / "scripts" / "run_wsl_c11_checks.py"),
                "--target",
                "gar-fy",
                "--root",
                str(root),
            ],
            cwd=str(root),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode != 0:
            print(f"{token}: C11 GAR/FY parity caught mutant ({case_id})", file=sys.stderr)
            print(res.stderr, file=sys.stderr)
            return 1
        return 0

    if case_id in ("M05", "M06"):
        res = subprocess.run(
            [
                sys.executable,
                "-B",
                str(root / "scripts" / "run_wsl_c11_checks.py"),
                "--target",
                "landlock",
                "--root",
                str(root),
            ],
            cwd=str(root),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode != 0:
            print(f"{token}: WSL2 C11 Landlock parity caught mutant ({case_id})", file=sys.stderr)
            print(res.stderr, file=sys.stderr)
            return 1
        return 0

    if case_id in ("M07", "M08"):
        test_name = (
            "test_witness_m07_frost_threshold_gate"
            if case_id == "M07"
            else "test_witness_m08_openmls_epoch_gate"
        )
        env["CARGO_NET_OFFLINE"] = "true"
        res = subprocess.run(
            [
                "cargo",
                "test",
                "--manifest-path",
                str(root / "harness" / "Cargo.toml"),
                "--offline",
                "--test",
                "realcode_golden_parity",
                test_name,
                "--",
                "--exact",
                "--nocapture",
            ],
            cwd=str(root),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode != 0:
            combined = res.stdout + "\n" + res.stderr
            print(
                f"{token}: Rust real-code witness caught upstream mutant ({case_id})",
                file=sys.stderr,
            )
            print(combined[-1500:], file=sys.stderr)
            return 1
        return 0

    if case_id == "M09":
        sys.path.insert(0, str(root / "src"))
        from proofdojo.engine import coop_sybil_split_credit

        got = coop_sybil_split_credit(5, 2, (1, 1))
        cap = (5 * 2) // 2
        if got > cap:
            print(f"{token}: Sybil split amplified credit {got} > {cap}", file=sys.stderr)
            return 1
        return 0

    if case_id in ("M10", "M11", "M12"):
        res = subprocess.run(
            [
                sys.executable,
                "-B",
                "-m",
                "proofdojo.cli",
                "verify-parity",
                "--golden",
                str(root / "artifacts" / "golden_vectors.json"),
            ],
            cwd=str(root),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode != 0:
            print(f"{token}: Golden-vector parity caught mutant ({case_id})", file=sys.stderr)
            print(res.stdout + res.stderr, file=sys.stderr)
            return 1
        return 0

    print(f"Unknown case_id: {case_id}", file=sys.stderr)
    return 2


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify a single isolated TempDir mutant case.")
    parser.add_argument("--case", required=True)
    parser.add_argument("--token", required=True)
    ns = parser.parse_args(argv)
    root = Path(__file__).resolve().parent.parent
    return run_case(root, ns.case, ns.token)


if __name__ == "__main__":
    sys.exit(main())
