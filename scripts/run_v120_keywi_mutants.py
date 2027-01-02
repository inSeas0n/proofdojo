#!/usr/bin/env python3
"""Isolated TemporaryDirectory() Mutant Verifier for ProofDojo v1.2.0 CTL/KeyWi & ZPD.

Strictly read-only on the live repository (`0` live repo mutations, `0` stray `.pytest_cache`
or `.pyc` files). Copies `src/proofdojo` and `tests/test_ctl_keywi_and_zpd.py` into disposable
`tempfile.TemporaryDirectory(prefix="proofdojo_v120_mut_")` directories and verifies 3/3
targeted security/pedagogy mutants are KILLED by pytest:
  - m01_drop_leaf_prefix: drop RFC-6962 `0x00` `LEAF_PREFIX` in `ctl_leaf_hash`
  - m02_admit_holdout_eval: allow `HOLDOUT_EVAL` admission in `horizon_pedagogy.py`
  - m03_bypass_peek_credit_cap: bypass peeked-answer zero-credit cap in `update_e_value`
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent


@dataclass(frozen=True)
class V120MutantSpec:
    mutant_id: str
    rel_target: str
    description: str
    needle: str
    replacement: str


V120_MUTANTS: tuple[V120MutantSpec, ...] = (
    V120MutantSpec(
        mutant_id="m01_drop_leaf_prefix",
        rel_target="src/proofdojo/ctl_keywi.py",
        description="Drop RFC-6962 0x00 LEAF_PREFIX domain separation in ctl_leaf_hash",
        needle="return hashlib.sha256(LEAF_PREFIX + raw).digest()",
        replacement="return hashlib.sha256(raw).digest()",
    ),
    V120MutantSpec(
        mutant_id="m02_admit_holdout_eval",
        rel_target="src/proofdojo/horizon_pedagogy.py",
        description="Admit HOLDOUT_EVAL items through the ACADEMY_OPEN split firewall",
        needle='ALLOWED_SPLITS: frozenset[str] = frozenset({"ACADEMY_OPEN"})',
        replacement='ALLOWED_SPLITS: frozenset[str] = frozenset({"ACADEMY_OPEN", "HOLDOUT_EVAL"})',
    ),
    V120MutantSpec(
        mutant_id="m03_bypass_peek_credit_cap",
        rel_target="src/proofdojo/horizon_pedagogy.py",
        description="Bypass peeked-answer zero-credit cap in update_e_value",
        needle="if attempt.peeked or not mutants_ok:",
        replacement="if not mutants_ok:",
    ),
)


def _hash_live_targets(root: Path) -> str:
    h = hashlib.sha256()
    targets: list[Path] = sorted((root / "src" / "proofdojo").rglob("*.py"))
    test_file = root / "tests" / "test_ctl_keywi_and_zpd.py"
    if test_file.is_file():
        targets.append(test_file)
    for p in targets:
        h.update(p.relative_to(root).as_posix().encode("utf-8"))
        h.update(b"\x00")
        h.update(p.read_bytes())
        h.update(b"\x00")
    return h.hexdigest()


def _run_single_mutant(root: Path, spec: V120MutantSpec) -> dict[str, Any]:
    td_obj = tempfile.TemporaryDirectory(prefix="proofdojo_v120_mut_")
    try:
        td_path = Path(td_obj.name)
        td_src = td_path / "src"
        td_tests = td_path / "tests"
        td_cache = td_path / "pytest_cache"
        td_tests.mkdir(parents=True, exist_ok=True)

        shutil.copytree(
            root / "src" / "proofdojo",
            td_src / "proofdojo",
            ignore=shutil.ignore_patterns("__pycache__", "*.pyc"),
        )
        shutil.copy2(
            root / "tests" / "test_ctl_keywi_and_zpd.py",
            td_tests / "test_ctl_keywi_and_zpd.py",
        )

        target_file = td_path / spec.rel_target
        orig_text = target_file.read_text(encoding="utf-8")
        occurrences = orig_text.count(spec.needle)
        if occurrences != 1:
            raise RuntimeError(
                f"Mutant {spec.mutant_id} needle expected 1 occurrence in {spec.rel_target}, found {occurrences}"
            )
        mutated_text = orig_text.replace(spec.needle, spec.replacement, 1)
        target_file.write_text(mutated_text, encoding="utf-8", newline="\n")

        env = dict(os.environ)
        env["PYTHONPATH"] = str(td_src)
        env["CUDA_VISIBLE_DEVICES"] = "-1"
        env["PYTHONUTF8"] = "1"
        env["PYTHONDONTWRITEBYTECODE"] = "1"

        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-m",
                "pytest",
                "-q",
                "-o",
                f"cache_dir={td_cache}",
                str(td_tests / "test_ctl_keywi_and_zpd.py"),
            ],
            cwd=str(td_path),
            env=env,
            capture_output=True,
            text=True,
            check=False,
            timeout=120,
        )
        killed = proc.returncode != 0
        summary_line = ""
        for line in reversed((proc.stdout + "\n" + proc.stderr).splitlines()):
            if line.strip():
                summary_line = line.strip()
                break
        return {
            "mutant_id": spec.mutant_id,
            "target": spec.rel_target,
            "description": spec.description,
            "returncode": proc.returncode,
            "killed": killed,
            "status": "KILLED" if killed else "SURVIVED",
            "pytest_summary": summary_line,
        }
    finally:
        td_obj.cleanup()


def _run_unmutated_baseline(root: Path) -> bool:
    td_obj = tempfile.TemporaryDirectory(prefix="proofdojo_v120_mut_")
    try:
        td_path = Path(td_obj.name)
        td_src = td_path / "src"
        td_tests = td_path / "tests"
        td_cache = td_path / "pytest_cache"
        td_tests.mkdir(parents=True, exist_ok=True)
        shutil.copytree(
            root / "src" / "proofdojo",
            td_src / "proofdojo",
            ignore=shutil.ignore_patterns("__pycache__", "*.pyc"),
        )
        shutil.copy2(
            root / "tests" / "test_ctl_keywi_and_zpd.py",
            td_tests / "test_ctl_keywi_and_zpd.py",
        )
        env = dict(os.environ)
        env["PYTHONPATH"] = str(td_src)
        env["CUDA_VISIBLE_DEVICES"] = "-1"
        env["PYTHONUTF8"] = "1"
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-m",
                "pytest",
                "-q",
                "-o",
                f"cache_dir={td_cache}",
                str(td_tests / "test_ctl_keywi_and_zpd.py"),
            ],
            cwd=str(td_path),
            env=env,
            capture_output=True,
            text=True,
            check=False,
            timeout=120,
        )
        return proc.returncode == 0
    finally:
        td_obj.cleanup()


def run_v120_mutants(root: Path = REPO_ROOT) -> dict[str, Any]:
    live_before = _hash_live_targets(root)
    baseline_passed = _run_unmutated_baseline(root)
    results = [_run_single_mutant(root, spec) for spec in V120_MUTANTS]
    live_after = _hash_live_targets(root)
    live_unchanged = live_before == live_after
    killed_count = sum(1 for r in results if r["killed"])
    total = len(results)
    ok = baseline_passed and (killed_count == total) and live_unchanged
    return {
        "schema": "proofdojo_v120_keywi_mutants.v1",
        "isolated_tempdir_only": True,
        "baseline_passed": baseline_passed,
        "mutants_killed": killed_count,
        "mutants_total": total,
        "live_repo_unchanged": live_unchanged,
        "live_sha256_before": live_before,
        "live_sha256_after": live_after,
        "ok": ok,
        "mutants": results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Read-only isolated TempDir mutant verifier for ProofDojo v1.2.0 CTL/KeyWi & ZPD."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        default=True,
        help="Run read-only isolated TempDir mutant verification (default).",
    )
    parser.parse_args(argv)

    report = run_v120_mutants(REPO_ROOT)
    print(json.dumps(report, indent=2))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
