#!/usr/bin/env python3
"""WSL2 Linux 6.18.58 C11 ASan+UBSan verifier for ProofDojo v0.4.0.

Compiles and runs `c_harness/landlock_parity.c` (against real `<linux/landlock.h>` ABI v7)
and `c_gar_fy/gar_fy_engine.c` inside WSL2 using `clang-18 -std=c11 -O2 -Wall -Wextra -Werror
-fsanitize=address,undefined`, outputting binaries strictly to WSL `/tmp` so the live repo
stays 100% write-free (`live_repo_unchanged == true`).
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path


def to_wsl_path(win_path: Path) -> str:
    return subprocess.check_output(
        ["wsl", "-e", "wslpath", "-a", str(win_path.resolve())],
        text=True,
        timeout=15,
    ).strip()


def run_landlock(root: Path, tamper_test: bool) -> int:
    src = root / "c_harness" / "landlock_parity.c"
    golden = root / "artifacts" / "golden_vectors.json"
    wsl_src = to_wsl_path(src)
    wsl_golden = to_wsl_path(golden)
    bin_path = f"/tmp/proofdojo_landlock_{os.getpid()}"

    cmd = (
        f"set -euo pipefail; "
        f"trap 'rm -f {bin_path}' EXIT; "
        f"clang-18 -std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined "
        f"'{wsl_src}' -lm -o '{bin_path}'; "
        f"'{bin_path}' '{wsl_golden}'"
    )
    res = subprocess.run(["wsl", "-e", "bash", "-lc", cmd], check=False, capture_output=True, text=True, timeout=60)
    if res.stdout:
        print(res.stdout, end="")
    if res.stderr:
        print(res.stderr, end="", file=sys.stderr)
    if res.returncode != 0:
        return res.returncode

    if tamper_test:
        rows = json.loads(golden.read_text(encoding="utf-8"))
        for row in rows:
            if row.get("label") == "os_landlock":
                row["expected"] = not bool(row["expected"])
                break
        with tempfile.TemporaryDirectory(prefix="proofdojo-ll-tamper-") as td:
            tampered = Path(td) / "tampered.json"
            tampered.write_text(json.dumps(rows), encoding="utf-8", newline="\n")
            wsl_tampered = to_wsl_path(tampered)
            tcmd = (
                f"set -euo pipefail; "
                f"trap 'rm -f {bin_path}_t' EXIT; "
                f"clang-18 -std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined "
                f"'{wsl_src}' -lm -o '{bin_path}_t'; "
                f"'{bin_path}_t' '{wsl_tampered}'"
            )
            tres = subprocess.run(["wsl", "-e", "bash", "-lc", tcmd], check=False, capture_output=True, text=True, timeout=60)
            if tres.returncode == 0 or "FAIL_PARITY_MISMATCH" not in tres.stderr:
                print(
                    f"FAIL: tamper test did not reject with FAIL_PARITY_MISMATCH (rc={tres.returncode})",
                    file=sys.stderr,
                )
                return 1
            print(json.dumps({"tamper_reject_verified": True, "token": "FAIL_PARITY_MISMATCH"}))
    return 0


def run_gar_fy(root: Path) -> int:
    src = root / "c_gar_fy" / "gar_fy_engine.c"
    golden = root / "artifacts" / "gar_fy_golden_vectors.json"
    wsl_src = to_wsl_path(src)
    wsl_golden = to_wsl_path(golden)
    bin_path = f"/tmp/proofdojo_gar_fy_{os.getpid()}"

    cmd = (
        f"set -euo pipefail; "
        f"trap 'rm -f {bin_path}' EXIT; "
        f"clang-18 -std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined "
        f"'{wsl_src}' -o '{bin_path}'; "
        f"'{bin_path}' --verify-json '{wsl_golden}'"
    )
    res = subprocess.run(["wsl", "-e", "bash", "-lc", cmd], check=False, capture_output=True, text=True, timeout=60)
    if res.stdout:
        print(res.stdout, end="")
    if res.stderr:
        print(res.stderr, end="", file=sys.stderr)
    return res.returncode


def run_pcek(root: Path) -> int:
    src = root / "c_sandbox" / "pcek_sandbox.c"
    wsl_src = to_wsl_path(src)
    bin_path = f"/tmp/proofdojo_pcek_{os.getpid()}"

    cmd = (
        f"set -euo pipefail; "
        f"trap 'rm -f {bin_path}' EXIT; "
        f"clang-18 -std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-omit-frame-pointer "
        f"'{wsl_src}' -o '{bin_path}'; "
        f"ASAN_OPTIONS=detect_leaks=0:abort_on_error=1:halt_on_error=1 "
        f"UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 '{bin_path}' --self-test; "
        f"ASAN_OPTIONS=detect_leaks=0:abort_on_error=1:halt_on_error=1 "
        f"UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 '{bin_path}' --eval-vectors"
    )
    res = subprocess.run(["wsl", "-e", "bash", "-lc", cmd], check=False, capture_output=True, text=True, timeout=90)
    if res.stdout:
        print(res.stdout, end="")
    if res.stderr:
        print(res.stderr, end="", file=sys.stderr)
    return res.returncode


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run WSL2 C11 ASan+UBSan parity checks.")
    parser.add_argument("--target", choices=("landlock", "gar-fy", "pcek", "all"), default="all")
    parser.add_argument("--root", default="", help="Repo root (defaults to parent of scripts/).")
    parser.add_argument("--tamper-test", action="store_true", help="Assert tampered JSON fails closed.")
    ns = parser.parse_args(argv)

    root = Path(ns.root).resolve() if ns.root else Path(__file__).resolve().parent.parent
    if ns.target in ("landlock", "all"):
        rc = run_landlock(root, ns.tamper_test)
        if rc != 0:
            return rc
    if ns.target in ("gar-fy", "all"):
        rc = run_gar_fy(root)
        if rc != 0:
            return rc
    if ns.target in ("pcek", "all"):
        rc = run_pcek(root)
        if rc != 0:
            return rc
    return 0


if __name__ == "__main__":
    sys.exit(main())
