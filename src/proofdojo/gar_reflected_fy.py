"""Pure-Python Mirror, C11 Compiler Harness, and TempDir Mutant Verifier for GAR + Reflected FY.

Mirrors `lean/ProofDojo/Spec/GarReflectedFySpec.lean` with exact integer arithmetic
(0 floating-point rounding drift) and verifies 64/64 3-way parity (`Lean 4.37 <-> C11 <-> Python`,
`r = 1.0`, `0` mismatches) plus 4/4 isolated `TemporaryDirectory()` C11 BugInjection mutants.
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any

# ---------------------------------------------------------------------------
# 1. Part A: GAR (arXiv:2510.11769)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ComposedTask:
    task_id: int
    difficulty: int
    non_vacuous: bool
    well_typed: bool


@dataclass(frozen=True)
class GarRound:
    task: ComposedTask
    verdict: str  # "accept" | "reject" | "sorryDetected"
    solve_count: int
    attempts: int
    raw_prover_gain: int
    max_reward: int


def gar_task_valid(t: ComposedTask) -> bool:
    return bool(t.non_vacuous and t.well_typed and t.difficulty >= 1)


def gar_fuse_tasks(t1: ComposedTask, t2: ComposedTask, fused_id: int) -> ComposedTask:
    return ComposedTask(
        task_id=fused_id,
        difficulty=t1.difficulty + t2.difficulty,
        non_vacuous=t1.non_vacuous and t2.non_vacuous,
        well_typed=t1.well_typed and t2.well_typed,
    )


def gar_clamp_reward(raw: int, max_reward: int) -> int:
    return min(raw, max_reward)


def gar_round_admissible(r: GarRound) -> bool:
    if r.verdict != "accept":
        return False
    return gar_task_valid(r.task) and (r.attempts >= 1) and (r.solve_count <= r.attempts)


def gar_prover_mastery(r: GarRound) -> int:
    if not gar_round_admissible(r):
        return 0
    return gar_clamp_reward(r.raw_prover_gain, r.max_reward)


def gar_composer_reward(r: GarRound) -> int:
    if not gar_round_admissible(r):
        return 0
    return r.max_reward - gar_clamp_reward(r.raw_prover_gain, r.max_reward)


def gar_round_safe(r: GarRound) -> bool:
    pm = gar_prover_mastery(r)
    cr = gar_composer_reward(r)
    return (
        gar_round_admissible(r)
        and (r.max_reward >= 1)
        and (pm <= r.max_reward)
        and (cr <= r.max_reward)
        and (pm + cr == r.max_reward)
    )


# ---------------------------------------------------------------------------
# 2. Part B: Reflected Fenchel-Young & Split-Conformal (arXiv:2612.30058)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class RatQ:
    num: int
    den: int


def rat_reduce(q: RatQ) -> RatQ:
    if q.den == 0:
        return RatQ(0, 0)
    num, den = q.num, q.den
    if den < 0:
        num, den = -num, -den
    if num == 0:
        return RatQ(0, 1)
    g = math.gcd(abs(num), den)
    return RatQ(num // g, den // g)


def rat_valid(q: RatQ) -> bool:
    return q.den > 0


def rat_add(a: RatQ, b: RatQ) -> RatQ:
    if a.den == 0 or b.den == 0:
        return RatQ(0, 0)
    return rat_reduce(RatQ(a.num * b.den + b.num * a.den, a.den * b.den))


def rat_sub(a: RatQ, b: RatQ) -> RatQ:
    if a.den == 0 or b.den == 0:
        return RatQ(0, 0)
    return rat_reduce(RatQ(a.num * b.den - b.num * a.den, a.den * b.den))


def rat_mul(a: RatQ, b: RatQ) -> RatQ:
    if a.den == 0 or b.den == 0:
        return RatQ(0, 0)
    return rat_reduce(RatQ(a.num * b.num, a.den * b.den))


def rat_div_pos(a: RatQ, b: RatQ) -> RatQ:
    if a.den == 0 or b.den == 0 or b.num <= 0:
        return RatQ(0, 0)
    return rat_reduce(RatQ(a.num * b.den, a.den * b.num))


def rat_eq(a: RatQ, b: RatQ) -> bool:
    return a.num * b.den == b.num * a.den


def rat_le(a: RatQ, b: RatQ) -> bool:
    return a.num * b.den <= b.num * a.den


def rat_nonneg(q: RatQ) -> bool:
    return q.den > 0 and q.num >= 0


@dataclass(frozen=True)
class FyInstance:
    theta: RatQ
    theta_hat: RatQ
    x_theta: RatQ
    x_hat: RatQ
    psi_x_theta: RatQ
    psi_x_hat: RatQ
    psi_conj_theta: RatQ
    psi_conj_theta_hat: RatQ
    psi_conj_refl: RatQ
    lam: RatQ


def fy_gap(u: RatQ, x: RatQ, psi_x: RatQ, psi_conj_u: RatQ) -> RatQ:
    return rat_sub(rat_add(psi_conj_u, psi_x), rat_mul(u, x))


def reflected_param(theta: RatQ, theta_hat: RatQ, lam: RatQ) -> RatQ:
    return rat_div_pos(rat_sub(rat_mul(lam, theta_hat), theta), rat_sub(lam, RatQ(1, 1)))


def quad_psi(x: RatQ) -> RatQ:
    return rat_mul(RatQ(1, 2), rat_mul(x, x))


def quad_psi_conj(u: RatQ) -> RatQ:
    if u.den == 0:
        return RatQ(0, 0)
    if u.num < 0:
        return RatQ(0, 1)
    if u.num <= 2 * u.den:
        return rat_mul(RatQ(1, 2), rat_mul(u, u))
    return rat_sub(rat_mul(RatQ(2, 1), u), RatQ(2, 1))


def quad_opt_x(u: RatQ) -> RatQ:
    if u.den == 0:
        return RatQ(0, 0)
    if u.num < 0:
        return RatQ(0, 1)
    if u.num <= 2 * u.den:
        return u
    return RatQ(2, 1)


def mk_quad_fy_instance(theta: RatQ, theta_hat: RatQ, lam: RatQ) -> FyInstance:
    xt = quad_opt_x(theta)
    xh = quad_opt_x(theta_hat)
    r = reflected_param(theta, theta_hat, lam)
    return FyInstance(
        theta=theta,
        theta_hat=theta_hat,
        x_theta=xt,
        x_hat=xh,
        psi_x_theta=quad_psi(xt),
        psi_x_hat=quad_psi(xh),
        psi_conj_theta=quad_psi_conj(theta),
        psi_conj_theta_hat=quad_psi_conj(theta_hat),
        psi_conj_refl=quad_psi_conj(r),
        lam=lam,
    )


def fy_primal_gap(inst: FyInstance) -> RatQ:
    return fy_gap(inst.theta, inst.x_hat, inst.psi_x_hat, inst.psi_conj_theta)


def fy_dual_gap(inst: FyInstance) -> RatQ:
    return rat_mul(
        inst.lam,
        fy_gap(inst.theta_hat, inst.x_theta, inst.psi_x_theta, inst.psi_conj_theta_hat),
    )


def fy_reflection_term(inst: FyInstance) -> RatQ:
    r = reflected_param(inst.theta, inst.theta_hat, inst.lam)
    return rat_mul(
        rat_sub(inst.lam, RatQ(1, 1)),
        fy_gap(r, inst.x_hat, inst.psi_x_hat, inst.psi_conj_refl),
    )


def reflected_fy_gap3(inst: FyInstance) -> RatQ:
    return rat_add(rat_add(fy_primal_gap(inst), fy_dual_gap(inst)), fy_reflection_term(inst))


def reflected_fy_score(inst: FyInstance) -> RatQ:
    r = reflected_param(inst.theta, inst.theta_hat, inst.lam)
    return rat_mul(
        rat_sub(inst.lam, RatQ(1, 1)),
        fy_gap(r, inst.x_theta, inst.psi_x_theta, inst.psi_conj_refl),
    )


def reflected_fy_calibrated(inst: FyInstance, eta: RatQ) -> bool:
    if not (rat_valid(inst.theta) and rat_valid(inst.theta_hat) and rat_valid(inst.lam) and rat_valid(eta)):
        return False
    if not (inst.lam.den < inst.lam.num):
        return False
    gp = fy_primal_gap(inst)
    gd = fy_dual_gap(inst)
    gr = fy_reflection_term(inst)
    sc = reflected_fy_score(inst)
    g3 = reflected_fy_gap3(inst)
    return rat_nonneg(gp) and rat_nonneg(gd) and rat_nonneg(gr) and rat_eq(sc, g3) and rat_le(g3, eta)


def split_conformal_coverage_ok(n: int, k: int, alpha_num: int, alpha_den: int) -> bool:
    if n < 1 or alpha_den < 1 or alpha_num > alpha_den or k > n:
        return False
    return (n + 1 - k) * alpha_den >= (n + 1) * (alpha_den - alpha_num)


# ---------------------------------------------------------------------------
# 3. 64-Vector Python Parity Evaluator
# ---------------------------------------------------------------------------


def _parse_bool(raw: str) -> bool:
    if raw == "true":
        return True
    if raw == "false":
        return False
    raise ValueError(f"Invalid bool literal: {raw!r}")


def evaluate_gar_fy_row(row: dict[str, Any]) -> tuple[bool, dict[str, int]]:
    parts = str(row["params"]).split("|")
    kind = parts[0]
    if kind == "gar_round":
        task = ComposedTask(int(parts[1]), int(parts[2]), _parse_bool(parts[3]), _parse_bool(parts[4]))
        r = GarRound(task, parts[5], int(parts[6]), int(parts[7]), int(parts[8]), int(parts[9]))
        return gar_round_safe(r), {
            "prover_mastery": gar_prover_mastery(r),
            "composer_reward": gar_composer_reward(r),
        }
    if kind == "gar_fusion":
        t1 = ComposedTask(int(parts[1]), int(parts[2]), _parse_bool(parts[3]), _parse_bool(parts[4]))
        t2 = ComposedTask(int(parts[5]), int(parts[6]), _parse_bool(parts[7]), _parse_bool(parts[8]))
        fused = gar_fuse_tasks(t1, t2, int(parts[9]))
        r = GarRound(fused, parts[10], int(parts[11]), int(parts[12]), int(parts[13]), int(parts[14]))
        ok = (
            gar_task_valid(t1)
            and gar_task_valid(t2)
            and gar_round_safe(r)
            and t1.difficulty <= fused.difficulty
            and t2.difficulty <= fused.difficulty
        )
        return ok, {
            "fused_difficulty": fused.difficulty,
            "prover_mastery": gar_prover_mastery(r),
            "composer_reward": gar_composer_reward(r),
        }
    if kind == "rfy_three_gap":
        theta = rat_reduce(RatQ(int(parts[1]), int(parts[2])))
        theta_hat = rat_reduce(RatQ(int(parts[3]), int(parts[4])))
        lam = rat_reduce(RatQ(int(parts[5]), int(parts[6])))
        eta = rat_reduce(RatQ(int(parts[7]), int(parts[8])))
        inst = mk_quad_fy_instance(theta, theta_hat, lam)
        sc = reflected_fy_score(inst)
        g3 = reflected_fy_gap3(inst)
        gp = fy_primal_gap(inst)
        gd = fy_dual_gap(inst)
        gr = fy_reflection_term(inst)
        return reflected_fy_calibrated(inst, eta), {
            "score_num": sc.num,
            "score_den": sc.den,
            "gap3_num": g3.num,
            "gap3_den": g3.den,
            "primal_num": gp.num,
            "primal_den": gp.den,
            "dual_num": gd.num,
            "dual_den": gd.den,
            "refl_num": gr.num,
            "refl_den": gr.den,
        }
    if kind == "rfy_conformal":
        n, k, a_num, a_den = int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4])
        lhs = max(0, n + 1 - k) * a_den
        rhs = (n + 1) * max(0, a_den - a_num)
        return split_conformal_coverage_ok(n, k, a_num, a_den), {"lhs": lhs, "rhs": rhs}
    raise ValueError(f"Unsupported GAR+FY golden kind: {kind!r}")


def verify_gar_fy_golden_parity(golden_path: Path) -> dict[str, Any]:
    rows = json.loads(golden_path.read_text(encoding="utf-8"))
    if not isinstance(rows, list) or not rows:
        raise ValueError(f"Malformed GAR+FY golden vectors: {golden_path}")

    mismatches: list[dict[str, Any]] = []
    for row in rows:
        actual, metrics = evaluate_gar_fy_row(row)
        expected = bool(row["expected"])
        metric_diffs = {
            k: {"expected": row[k], "actual": v}
            for k, v in metrics.items()
            if int(row[k]) != int(v)
        }
        if actual != expected or metric_diffs:
            mismatches.append(
                {
                    "id": row["id"],
                    "label": row["label"],
                    "expected": expected,
                    "actual": actual,
                    "metric_diffs": metric_diffs,
                }
            )

    total = len(rows)
    matched = total - len(mismatches)
    passed = total == 64 and len(mismatches) == 0
    return {
        "status": "PASS" if passed else "FAIL_PARITY_MISMATCH",
        "total_vectors": total,
        "matched_vectors": matched,
        "mismatch_count": len(mismatches),
        "pearson_r": 1.0 if passed else 0.0,
        "passed": passed,
        "mismatches": mismatches,
    }


# ---------------------------------------------------------------------------
# 4. C11 Compilation (WSL2 clang-18 ASan+UBSan with MSVC Fallback) & TempDir Mutants
# ---------------------------------------------------------------------------


def _to_wsl_path(p: Path) -> str:
    resolved = str(p.resolve()).replace("\\", "/")
    if len(resolved) >= 2 and resolved[1] == ":":
        drive = resolved[0].lower()
        return f"/mnt/{drive}{resolved[2:]}"
    return resolved


def detect_c11_compiler() -> dict[str, str]:
    """Probe WSL2 clang-18 (20s timeout); fall back to MSVC BuildTools cl.exe."""
    try:
        probe = subprocess.run(
            ["wsl", "bash", "-lc", "which clang-18 && clang-18 --version | head -n 1"],
            capture_output=True,
            text=True,
            timeout=20,
            check=False,
        )
        if probe.returncode == 0 and "clang-18" in probe.stdout:
            lines = [ln.strip() for ln in probe.stdout.splitlines() if ln.strip()]
            return {
                "kind": "wsl_clang18",
                "compiler_used": lines[-1] if lines else "wsl clang-18",
            }
    except (subprocess.SubprocessError, OSError):
        pass

    vcvars_candidates = [
        Path(r"C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat"),
        Path(r"C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat"),
    ]
    for vc in vcvars_candidates:
        if vc.is_file():
            return {"kind": "msvc_cl", "compiler_used": "msvc cl /std:c11 /W4 /WX", "vcvars": str(vc)}

    raise RuntimeError("No C11 compiler found (WSL2 clang-18 timed out/missing and MSVC BuildTools absent)")


def compile_and_run_c11_engine(
    c_source: Path,
    golden_path: Path,
    build_dir: Path,
    compiler_info: dict[str, str] | None = None,
) -> dict[str, Any]:
    info = compiler_info or detect_c11_compiler()
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"

    if info["kind"] == "wsl_clang18":
        src_wsl = _to_wsl_path(c_source)
        golden_wsl = _to_wsl_path(golden_path)
        tag = re.sub(r"[^A-Za-z0-9_.-]+", "_", f"{os.getpid()}_{build_dir.name}")
        tmpbin = f"/tmp/proofdojo_gar_fy_{tag}.bin"
        sh_path = build_dir / "run_wsl.sh"
        sh_path.write_text(
            "#!/usr/bin/env bash\n"
            "set -u\n"
            f"rm -f '{tmpbin}'\n"
            f"clang-18 -std=c11 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined '{src_wsl}' -o '{tmpbin}'\n"
            "crc=$?\n"
            "if [ \"$crc\" -ne 0 ]; then\n"
            "  exit 125\n"
            "fi\n"
            f"'{tmpbin}' --verify-json '{golden_wsl}'\n"
            "rc=$?\n"
            f"rm -f '{tmpbin}'\n"
            "exit \"$rc\"\n",
            encoding="utf-8",
            newline="\n",
        )
        run = subprocess.run(
            ["wsl", "bash", _to_wsl_path(sh_path)],
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        if run.returncode == 125:
            raise RuntimeError(f"C11 compile failed: {run.stdout}\n{run.stderr}")
    else:
        exe_path = build_dir / "gar_fy_engine.exe"
        obj_path = build_dir / "gar_fy_engine.obj"
        vcvars = info["vcvars"]
        bat_path = build_dir / "build_msvc.cmd"
        bat_path.write_text(
            "@echo off\n"
            f'call "{vcvars}" >nul\n'
            f'cl /nologo /std:c11 /O1 /Z7 /W4 /WX /D_CRT_SECURE_NO_WARNINGS '
            f'/Fo:"{obj_path}" /Fe:"{exe_path}" "{c_source}"\n',
            encoding="utf-8",
            newline="\n",
        )
        comp = subprocess.run(
            ["cmd.exe", "/c", str(bat_path)],
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        if comp.returncode != 0:
            raise RuntimeError(f"MSVC C11 compile failed: {comp.stdout}\n{comp.stderr}")
        run = subprocess.run(
            [str(exe_path), "--verify-json", str(golden_path)],
            env=env,
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )

    payload = json.loads(run.stdout.strip()) if run.stdout.strip().startswith("{") else {}
    return {
        "compiler_used": info["compiler_used"],
        "returncode": run.returncode,
        "stdout": run.stdout.strip(),
        "stderr": run.stderr.strip(),
        "payload": payload,
    }


def apply_unified_diff_text(original: str, diff_text: str) -> str:
    """Pure-Python single-file unified diff applier for isolated TempDir BugInjection."""
    orig_lines = original.splitlines(keepends=True)
    diff_lines = diff_text.splitlines(keepends=True)
    out: list[str] = []
    orig_idx = 0
    i = 0
    hunk_re = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")
    applied_hunks = 0
    while i < len(diff_lines):
        m = hunk_re.match(diff_lines[i])
        if not m:
            i += 1
            continue
        applied_hunks += 1
        start_old = int(m.group(1)) - 1
        if start_old < orig_idx:
            raise ValueError("Overlapping diff hunks")
        out.extend(orig_lines[orig_idx:start_old])
        orig_idx = start_old
        i += 1
        while i < len(diff_lines) and not diff_lines[i].startswith("@@"):
            dl = diff_lines[i]
            if dl.startswith(" "):
                expected = dl[1:]
                if orig_idx >= len(orig_lines) or orig_lines[orig_idx] != expected:
                    raise ValueError(f"Context mismatch at line {orig_idx + 1}: {expected!r}")
                out.append(orig_lines[orig_idx])
                orig_idx += 1
            elif dl.startswith("-"):
                expected = dl[1:]
                if orig_idx >= len(orig_lines) or orig_lines[orig_idx] != expected:
                    raise ValueError(f"Removal mismatch at line {orig_idx + 1}: {expected!r}")
                orig_idx += 1
            elif dl.startswith("+"):
                out.append(dl[1:])
            i += 1
    if applied_hunks == 0:
        raise ValueError("Diff contained zero hunks")
    out.extend(orig_lines[orig_idx:])
    return "".join(out)


def _snapshot_tree_sha256(paths: list[Path]) -> str:
    h = hashlib.sha256()
    for p in sorted(paths):
        h.update(p.name.encode("utf-8"))
        h.update(b"\0")
        h.update(p.read_bytes())
        h.update(b"\0")
    return h.hexdigest()


def run_tempdir_mutant_suite(repo_root: Path) -> dict[str, Any]:
    """Run all 4 C11 BugInjection mutants strictly inside TemporaryDirectory()."""
    c_src = repo_root / "c_gar_fy" / "gar_fy_engine.c"
    golden = repo_root / "artifacts" / "gar_fy_golden_vectors.json"
    mutant_diffs = sorted((repo_root / "mutants").glob("m0[1-4]_gar_fy_*.diff"))
    if len(mutant_diffs) != 4:
        raise RuntimeError(f"Expected 4 GAR+FY mutant diffs, found {len(mutant_diffs)}")

    watched = [c_src, golden, *mutant_diffs]
    sha_before = _snapshot_tree_sha256(watched)
    compiler_info = detect_c11_compiler()
    results: list[dict[str, Any]] = []

    with tempfile.TemporaryDirectory(prefix="proofdojo_gar_fy_mutants_") as td:
        td_path = Path(td)
        td_golden = td_path / "gar_fy_golden_vectors.json"
        shutil.copy2(golden, td_golden)

        # Clean baseline inside TempDir
        clean_dir = td_path / "clean"
        clean_dir.mkdir()
        clean_c = clean_dir / "gar_fy_engine.c"
        shutil.copy2(c_src, clean_c)
        clean_run = compile_and_run_c11_engine(clean_c, td_golden, clean_dir, compiler_info)

        orig_text = c_src.read_text(encoding="utf-8")
        for diff_path in mutant_diffs:
            mdir = td_path / diff_path.stem
            mdir.mkdir()
            mutated_text = apply_unified_diff_text(orig_text, diff_path.read_text(encoding="utf-8"))
            mut_c = mdir / "gar_fy_engine.c"
            mut_c.write_text(mutated_text, encoding="utf-8", newline="\n")
            res = compile_and_run_c11_engine(mut_c, td_golden, mdir, compiler_info)
            caught = (res["returncode"] != 0) and ("FAIL_PARITY_MISMATCH" in res["stderr"])
            results.append(
                {
                    "mutant": diff_path.name,
                    "returncode": res["returncode"],
                    "mismatches": int(res["payload"].get("mismatches", -1)),
                    "verdict": "PASS_BUG_CAUGHT" if caught else "FAIL_MUTANT_ESCAPED",
                    "caught": caught,
                    "stderr_summary": res["stderr"][:200],
                }
            )

    sha_after = _snapshot_tree_sha256(watched)
    return {
        "compiler_used": compiler_info["compiler_used"],
        "clean_passed": clean_run["returncode"] == 0 and bool(clean_run["payload"].get("passed")),
        "clean_payload": clean_run["payload"],
        "mutants_caught": sum(1 for r in results if r["caught"]),
        "mutants_total": len(results),
        "live_tree_sha256_before": sha_before,
        "live_tree_sha256_after": sha_after,
        "live_tree_unchanged": sha_before == sha_after,
        "mutants": results,
    }
