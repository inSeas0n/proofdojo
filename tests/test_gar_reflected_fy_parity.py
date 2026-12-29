"""3-Way Parity (Lean 4.37 <-> C11 <-> Python), Tampered-JSON Control & 4/4 TempDir Mutants."""

from __future__ import annotations

import json
import tempfile
from pathlib import Path

from proofdojo.gar_reflected_fy import (
    compile_and_run_c11_engine,
    detect_c11_compiler,
    run_tempdir_mutant_suite,
    verify_gar_fy_golden_parity,
)

ROOT = Path(__file__).resolve().parent.parent
GOLDEN = ROOT / "artifacts" / "gar_fy_golden_vectors.json"
C_ENGINE = ROOT / "c_gar_fy" / "gar_fy_engine.c"


def test_gar_fy_64_golden_vectors_python_parity() -> None:
    """All 64 Lean-emitted GAR + Reflected FY vectors (32 accept + 32 reject) match Python with r=1.0."""
    rows = json.loads(GOLDEN.read_text(encoding="utf-8"))
    assert len(rows) == 64
    assert sum(1 for r in rows if r["expected"] is True) == 32
    assert sum(1 for r in rows if r["expected"] is False) == 32

    report = verify_gar_fy_golden_parity(GOLDEN)
    assert report["passed"] is True
    assert report["status"] == "PASS"
    assert report["total_vectors"] == 64
    assert report["matched_vectors"] == 64
    assert report["mismatch_count"] == 0
    assert report["pearson_r"] == 1.0


def test_gar_fy_tampered_json_fails_closed_python_and_c11(tmp_path: Path) -> None:
    """Flipping any expected verdict MUST return FAIL_PARITY_MISMATCH in both Python and C11."""
    rows = json.loads(GOLDEN.read_text(encoding="utf-8"))
    rows[0]["expected"] = not bool(rows[0]["expected"])
    tampered = tmp_path / "tampered_gar_fy_golden.json"
    tampered.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8", newline="\n")

    py_rep = verify_gar_fy_golden_parity(tampered)
    assert py_rep["passed"] is False
    assert py_rep["status"] == "FAIL_PARITY_MISMATCH"
    assert py_rep["mismatch_count"] == 1

    compiler_info = detect_c11_compiler()
    with tempfile.TemporaryDirectory(prefix="proofdojo_tamper_c11_") as td:
        c_res = compile_and_run_c11_engine(C_ENGINE, tampered, Path(td), compiler_info)
    assert c_res["returncode"] != 0
    assert "FAIL_PARITY_MISMATCH" in c_res["stderr"]
    assert c_res["payload"]["mismatches"] == 1


def test_gar_fy_c11_64_parity_and_4_of_4_tempdir_mutants() -> None:
    """Verify 64/64 C11 parity + 4/4 isolated TempDir BugInjection mutants + unchanged live tree SHA-256."""
    rep = run_tempdir_mutant_suite(ROOT)
    assert rep["compiler_used"], "compiler_used must be recorded"
    assert rep["clean_passed"] is True
    assert rep["clean_payload"]["vectors_checked"] == 64
    assert rep["clean_payload"]["matched"] == 64
    assert rep["clean_payload"]["mismatches"] == 0
    assert rep["clean_payload"]["pearson_r"] == 1.0
    assert rep["mutants_total"] == 4
    assert rep["mutants_caught"] == 4, rep["mutants"]
    for m in rep["mutants"]:
        assert m["verdict"] == "PASS_BUG_CAUGHT", m
        assert m["caught"] is True, m
        assert m["returncode"] != 0, m
    assert rep["live_tree_unchanged"] is True
    assert rep["live_tree_sha256_before"] == rep["live_tree_sha256_after"]
