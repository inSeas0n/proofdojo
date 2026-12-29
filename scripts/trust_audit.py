"""Anti-Goodhart Dual-TCB Auditor for ProofDojo.

Reports both:
  - 4-strata project-owned TCB (Tier-1 Spec/SecuritySpec.lean <= 5.0% ex-vendor), and
  - 5-strata inclusive TCB (including vendored ConstellationCoreSingle.lean v2.4.0).

Uses string-literal-aware Lean and Python comment stripping so embedded comment
tokens inside string literals never corrupt LOC counts (enforced via --self-test).
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any


def count_lean_loc(source: str) -> int:
    """Count non-blank, non-comment Lean 4 LOC with string-literal & nested `/- -/` awareness."""
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_str = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    return sum(1 for line in "".join(out).splitlines() if line.strip())


def count_python_loc(source: str) -> int:
    """Count non-blank, non-comment Python LOC with string-literal awareness."""
    count = 0
    for raw in source.splitlines():
        in_sq = False
        in_dq = False
        buf: list[str] = []
        i = 0
        while i < len(raw):
            ch = raw[i]
            if (in_sq or in_dq) and ch == "\\" and i + 1 < len(raw):
                buf.append(raw[i : i + 2])
                i += 2
                continue
            if ch == "'" and not in_dq:
                in_sq = not in_sq
                buf.append(ch)
            elif ch == '"' and not in_sq:
                in_dq = not in_dq
                buf.append(ch)
            elif ch == "#" and not in_sq and not in_dq:
                break
            else:
                buf.append(ch)
            i += 1
        if "".join(buf).strip():
            count += 1
    return count


def count_c_loc(source: str) -> int:
    """Count non-blank, non-comment C11 LOC with string-literal & `/* */` / `//` awareness."""
    out: list[str] = []
    i = 0
    n = len(source)
    in_block = False
    in_str = False
    in_chr = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if in_str or in_chr:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if in_str and ch == '"':
                in_str = False
            elif in_chr and ch == "'":
                in_chr = False
            i += 1
            continue
        if in_block:
            if ch == "*" and nxt == "/":
                in_block = False
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "'":
            in_chr = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "*":
            in_block = True
            i += 2
        elif ch == "/" and nxt == "/":
            while i < n and source[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    return sum(1 for line in "".join(out).splitlines() if line.strip())


def audit_repo(root: Path) -> dict[str, Any]:
    spec_dir = root / "lean" / "ProofDojo" / "Spec"
    spec_file = spec_dir / "SecuritySpec.lean"
    hoisted_file = spec_dir / "HoistedSpec.lean"
    gar_fy_spec_file = spec_dir / "GarReflectedFySpec.lean"
    vendor_file = root / "lean" / "Vendor" / "ConstellationCoreSingle.lean"

    spec_files = sorted(spec_dir.glob("*.lean")) if spec_dir.exists() else []
    security_spec_loc = count_lean_loc(spec_file.read_text(encoding="utf-8")) if spec_file.exists() else 0
    hoisted_spec_loc = count_lean_loc(hoisted_file.read_text(encoding="utf-8")) if hoisted_file.exists() else 0
    gar_fy_spec_loc = (
        count_lean_loc(gar_fy_spec_file.read_text(encoding="utf-8")) if gar_fy_spec_file.exists() else 0
    )
    tier1_loc = sum(count_lean_loc(p.read_text(encoding="utf-8")) for p in spec_files)
    vendor_loc = count_lean_loc(vendor_file.read_text(encoding="utf-8")) if vendor_file.exists() else 0

    owned_lean_files = [
        p
        for p in (root / "lean").rglob("*.lean")
        if "Vendor" not in p.parts and ".lake" not in p.parts and "neg" not in p.parts
    ]
    owned_lean_total = sum(count_lean_loc(p.read_text(encoding="utf-8")) for p in owned_lean_files)
    proofs_and_models_loc = owned_lean_total - tier1_loc

    py_files = [
        p
        for base in (root / "src", root / "scripts", root / "tests")
        if base.exists()
        for p in base.rglob("*.py")
    ]
    host_py_loc = sum(count_python_loc(p.read_text(encoding="utf-8")) for p in py_files)

    c_files = [p for base in (root / "c_gar_fy",) if base.exists() for p in base.rglob("*.c")]
    host_c_loc = sum(count_c_loc(p.read_text(encoding="utf-8")) for p in c_files)

    owned_total = tier1_loc + proofs_and_models_loc + host_py_loc + host_c_loc
    inclusive_total = owned_total + vendor_loc
    beta_ex_vendor_pct = round((100.0 * tier1_loc) / owned_total, 4) if owned_total > 0 else 100.0
    beta_inclusive_pct = (
        round((100.0 * tier1_loc) / inclusive_total, 4) if inclusive_total > 0 else 100.0
    )

    passed = (tier1_loc > 0) and (beta_ex_vendor_pct <= 5.0)
    return {
        "schema": "proofdojo_dual_tcb.v1",
        "anti_goodhart_vendor_excluded": True,
        "security_spec_loc": security_spec_loc,
        "hoisted_spec_loc": hoisted_spec_loc,
        "gar_fy_spec_loc": gar_fy_spec_loc,
        "tier1_spec_loc": tier1_loc,
        "proofs_and_models_loc": proofs_and_models_loc,
        "host_python_loc": host_py_loc,
        "host_c_loc": host_c_loc,
        "owned_total_loc": owned_total,
        "vendor_loc": vendor_loc,
        "inclusive_total_loc": inclusive_total,
        "beta_audit_ex_vendor_pct": beta_ex_vendor_pct,
        "beta_audit_inclusive_pct": beta_inclusive_pct,
        "threshold_pct": 5.0,
        "passed": passed,
    }


def run_self_test() -> None:
    """Hard-negative lexer self-tests verifying comment tokens inside strings are preserved."""
    lean_sample = 'def s := "-- not a comment /- still string -/"\n-- real comment\ndef x := 1\n'
    assert count_lean_loc(lean_sample) == 2, "Lean string-literal comment mask failed"
    py_sample = 'x = "# not a comment"\n# real comment\ny = 2\n'
    assert count_python_loc(py_sample) == 2, "Python string-literal comment mask failed"
    c_sample = 'const char *s = "// not comment /* still */";\n// real\nint y = 2;\n'
    assert count_c_loc(c_sample) == 2, "C string-literal comment mask failed"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Anti-Goodhart Dual-TCB Auditor for ProofDojo.")
    parser.add_argument("--root", default=".", help="Repository root path.")
    parser.add_argument("--self-test", action="store_true", help="Run hard-negative lexer checks.")
    ns = parser.parse_args(argv)
    if ns.self_test:
        run_self_test()
    report = audit_repo(Path(ns.root).resolve())
    print(json.dumps(report, indent=2))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
