#!/usr/bin/env python3
"""Offline reproducible builder for `pcek_wasm.wasm` (zero external Rust crates).

Usage:
    python build_wasm.py [--out PATH]

Builds `pcek_wasm` for `wasm32-unknown-unknown --release --offline`, prints JSON metadata
including byte size and SHA-256 digest, and optionally copies the compiled `.wasm` to `--out`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path


def main() -> int:
    parser = argparse.ArgumentParser(description="Build pcek_wasm.wasm offline and report size + SHA-256.")
    parser.add_argument("--out", type=Path, default=None, help="Optional destination path for pcek_wasm.wasm")
    args = parser.parse_args()

    kernel_dir = Path(__file__).resolve().parent
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"

    cmd = [
        "cargo",
        "build",
        "--offline",
        "--release",
        "--target",
        "wasm32-unknown-unknown",
        "-p",
        "pcek_wasm",
    ]
    res = subprocess.run(cmd, cwd=kernel_dir, env=env, capture_output=True, text=True, check=False)
    if res.returncode != 0:
        sys.stderr.write(res.stdout)
        sys.stderr.write(res.stderr)
        return res.returncode

    wasm_path = kernel_dir / "target" / "wasm32-unknown-unknown" / "release" / "pcek_wasm.wasm"
    if not wasm_path.is_file():
        sys.stderr.write("ERROR: compiled pcek_wasm.wasm not found\n")
        return 1

    data = wasm_path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()

    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(wasm_path, args.out)

    print(
        json.dumps(
            {
                "artifact": "pcek_wasm.wasm",
                "target": "wasm32-unknown-unknown",
                "offline": True,
                "zero_external_crates": True,
                "bytes": len(data),
                "sha256": digest,
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
