#!/usr/bin/env python3
"""Isolated TemporaryDirectory() Mutant Runner for ProofDojo v1.0.0 Pillar 53 (`m13..m18`).

Applies unified `.diff` patches strictly inside disposable `tempfile.TemporaryDirectory()`
copies (`live_repo_unchanged == true`):
  - `m13_c11_skip_memfd_seals.diff`       (WSL2 C11 ASan+UBSan)
  - `m14_c11_bypass_seccomp_filter.diff`  (WSL2 C11 ASan+UBSan)
  - `m15_rust_drop_domain_tag.diff`       (Zero-crate Rust native + compiled `.wasm`)
  - `m16_rust_skip_ed25519_s_canonical.diff` (Zero-crate Rust native + compiled `.wasm`)
  - `m17_rust_allow_dup_witness.diff`     (Zero-crate Rust native + offline cargo test)
  - `m18_rust_fsrs_skip_prereq.diff`      (Zero-crate Rust native + compiled `.wasm`)

Usage:
    python scripts/run_pcek_mutants.py          # Run all 6 & write sanitized receipt
    python scripts/run_pcek_mutants.py --check  # Read-only verification against receipt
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
class MutantCase:
    case_id: str
    category: str
    patch_rel: str
    token: str
    wasm_probe: str | None


MUTANT_CASES: tuple[MutantCase, ...] = (
    MutantCase(
        case_id="M13",
        category="C11_PCEK_MEMFD",
        patch_rel="mutants/m13_c11_skip_memfd_seals.diff",
        token="WITNESS_M13_C11_SKIP_MEMFD_SEALS",
        wasm_probe=None,
    ),
    MutantCase(
        case_id="M14",
        category="C11_PCEK_SECCOMP",
        patch_rel="mutants/m14_c11_bypass_seccomp_filter.diff",
        token="WITNESS_M14_C11_BYPASS_SECCOMP",
        wasm_probe=None,
    ),
    MutantCase(
        case_id="M15",
        category="RUST_WASM_SHA256_DOMAIN",
        patch_rel="mutants/m15_rust_drop_domain_tag.diff",
        token="WITNESS_M15_RUST_DROP_DOMAIN_TAG",
        wasm_probe="m15_domain_tag",
    ),
    MutantCase(
        case_id="M16",
        category="RUST_WASM_ED25519_CANONICAL",
        patch_rel="mutants/m16_rust_skip_ed25519_s_canonical.diff",
        token="WITNESS_M16_RUST_SKIP_ED25519_S_CANONICAL",
        wasm_probe="m16_ed25519_s",
    ),
    MutantCase(
        case_id="M17",
        category="RUST_TLOG_DUP_WITNESS",
        patch_rel="mutants/m17_rust_allow_dup_witness.diff",
        token="WITNESS_M17_RUST_ALLOW_DUP_WITNESS",
        wasm_probe=None,
    ),
    MutantCase(
        case_id="M18",
        category="RUST_WASM_FSRS_PREREQ",
        patch_rel="mutants/m18_rust_fsrs_skip_prereq.diff",
        token="WITNESS_M18_RUST_FSRS_SKIP_PREREQ",
        wasm_probe="m18_fsrs_prereq",
    ),
)

NODE_MUTANT_WASM_PROBE = r"""
const fs = require('node:fs');
const wasmPath = process.argv[1];
const probeName = process.argv[2];

function hexToBytes(hex) {
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) out[i] = parseInt(hex.slice(2 * i, 2 * i + 2), 16);
  return out;
}
function bytesToHex(bytes) {
  return Array.from(bytes, (b) => b.toString(16).padStart(2, '0')).join('');
}

(async () => {
  const { instance } = await WebAssembly.instantiate(fs.readFileSync(wasmPath), {});
  const ex = instance.exports;
  function writeIn(bytes) {
    for (let i = 0; i < bytes.length; i++) ex.pcek_in_set(i, bytes[i]);
  }
  function readOut(len) {
    const out = new Uint8Array(len);
    for (let i = 0; i < len; i++) out[i] = ex.pcek_out_get(i) & 0xff;
    return out;
  }

  let ok = false;
  if (probeName === 'm15_domain_tag') {
    const data = Buffer.from('abc', 'utf8');
    writeIn(data);
    ex.pcek_sha256(data.length);
    const raw = bytesToHex(readOut(32));
    writeIn(data);
    ex.pcek_domain_sha256(data.length);
    const dom = bytesToHex(readOut(32));
    ok = (dom !== raw);
  } else if (probeName === 'm16_ed25519_s') {
    const pk = hexToBytes('d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a');
    const sig = hexToBytes('e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b');
    const orderL = [
      0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58,
      0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde, 0x14,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10,
    ];
    let carry = 0;
    for (let i = 0; i < 32; i++) {
      const s = sig[32 + i] + orderL[i] + carry;
      sig[32 + i] = s & 0xff;
      carry = s >> 8;
    }
    writeIn(new Uint8Array([...pk, ...sig]));
    const mask = ex.pcek_ed25519_verify(0) >>> 0;
    ok = ((mask & 1) === 0) && ((mask & 2) === 0);
  } else if (probeName === 'm18_fsrs_prereq') {
    const r = ex.pcek_eval_scenario(10) >>> 0;
    ok = (r === 0);
  }
  process.exit(ok ? 0 : 1);
})().catch((err) => {
  console.error(err);
  process.exit(2);
});
"""


def _base_env() -> dict[str, str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["PYTHONUTF8"] = "1"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["CARGO_NET_OFFLINE"] = "true"
    return env


def _to_wsl_path(win_path: Path) -> str:
    return subprocess.check_output(
        ["wsl", "-e", "wslpath", "-a", str(win_path.resolve())],
        text=True,
        timeout=15,
    ).strip()


def _hash_live_targets(root: Path) -> str:
    h = hashlib.sha256()
    for rel_dir in ("c_sandbox", "rust_kernel/crates"):
        base = root / rel_dir
        for p in sorted(base.rglob("*")):
            if p.is_file() and "target" not in p.parts:
                h.update(p.relative_to(root).as_posix().encode("utf-8"))
                h.update(b"\0")
                h.update(p.read_bytes())
                h.update(b"\0")
    return h.hexdigest()


def _run_c11_mutant(root: Path, case: MutantCase) -> dict[str, Any]:
    patch_path = root / case.patch_rel
    patch_sha = hashlib.sha256(patch_path.read_bytes()).hexdigest()
    with tempfile.TemporaryDirectory(prefix=f"proofdojo_{case.case_id}_") as td:
        td_path = Path(td)
        shutil.copytree(root / "c_sandbox", td_path / "c_sandbox")
        ap = subprocess.run(
            ["git", "apply", str(patch_path)],
            cwd=str(td_path),
            capture_output=True,
            text=True,
            check=False,
        )
        if ap.returncode != 0:
            raise RuntimeError(f"git apply failed for {case.case_id}: {ap.stderr}")

        wsl_src = _to_wsl_path(td_path / "c_sandbox" / "pcek_sandbox.c")
        bin_path = f"/tmp/proofdojo_mut_{case.case_id}_{os.getpid()}"
        cmd = (
            f"set -euo pipefail; "
            f"trap 'rm -f {bin_path}' EXIT; "
            f"clang-18 -std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-omit-frame-pointer "
            f"'{wsl_src}' -o '{bin_path}'; "
            f"ASAN_OPTIONS=detect_leaks=0:abort_on_error=1:halt_on_error=1 "
            f"UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 '{bin_path}' --self-test"
        )
        res = subprocess.run(
            ["wsl", "-e", "bash", "-lc", cmd],
            capture_output=True,
            text=True,
            check=False,
            timeout=90,
        )
        caught = (res.returncode != 0) and (case.token in (res.stdout + res.stderr))
        return {
            "case_id": case.case_id,
            "category": case.category,
            "patch": case.patch_rel,
            "patch_sha256": patch_sha,
            "witness_token": case.token,
            "native_caught": caught,
            "wasm_caught": None,
            "status": "PASS_BUG_CAUGHT" if caught else "FAIL_SILENT_PASS_MIRAGE",
        }


def _run_rust_mutant(root: Path, case: MutantCase) -> dict[str, Any]:
    patch_path = root / case.patch_rel
    patch_sha = hashlib.sha256(patch_path.read_bytes()).hexdigest()
    env = _base_env()
    with tempfile.TemporaryDirectory(prefix=f"proofdojo_{case.case_id}_") as td:
        td_path = Path(td)
        shutil.copytree(
            root / "rust_kernel",
            td_path / "rust_kernel",
            ignore=shutil.ignore_patterns("target"),
        )
        ap = subprocess.run(
            ["git", "apply", str(patch_path)],
            cwd=str(td_path),
            capture_output=True,
            text=True,
            check=False,
        )
        if ap.returncode != 0:
            raise RuntimeError(f"git apply failed for {case.case_id}: {ap.stderr}")

        rk = td_path / "rust_kernel"
        test_res = subprocess.run(
            ["cargo", "test", "--offline", "-p", "pcek_core"],
            cwd=str(rk),
            env=env,
            capture_output=True,
            text=True,
            check=False,
            timeout=120,
        )
        native_caught = test_res.returncode != 0

        wasm_caught: bool | None = None
        if case.wasm_probe is not None:
            wbuild = subprocess.run(
                [
                    "cargo",
                    "build",
                    "--offline",
                    "--release",
                    "--target",
                    "wasm32-unknown-unknown",
                    "-p",
                    "pcek_wasm",
                ],
                cwd=str(rk),
                env=env,
                capture_output=True,
                text=True,
                check=False,
                timeout=120,
            )
            if wbuild.returncode != 0:
                raise RuntimeError(f"WASM build failed in mutant {case.case_id}: {wbuild.stderr}")
            wasm_bin = rk / "target" / "wasm32-unknown-unknown" / "release" / "pcek_wasm.wasm"
            nres = subprocess.run(
                ["node", "-e", NODE_MUTANT_WASM_PROBE, str(wasm_bin), case.wasm_probe],
                cwd=str(td_path),
                env=env,
                capture_output=True,
                text=True,
                check=False,
                timeout=30,
            )
            wasm_caught = nres.returncode == 1

        both_ok = native_caught and (wasm_caught is not False)
        return {
            "case_id": case.case_id,
            "category": case.category,
            "patch": case.patch_rel,
            "patch_sha256": patch_sha,
            "witness_token": case.token,
            "native_caught": native_caught,
            "wasm_caught": wasm_caught,
            "status": "PASS_BUG_CAUGHT" if both_ok else "FAIL_SILENT_PASS_MIRAGE",
        }


def run_all_pcek_mutants(root: Path) -> dict[str, Any]:
    live_before = _hash_live_targets(root)
    results: list[dict[str, Any]] = []
    for case in MUTANT_CASES:
        if case.category.startswith("C11_"):
            results.append(_run_c11_mutant(root, case))
        else:
            results.append(_run_rust_mutant(root, case))
    live_after = _hash_live_targets(root)
    caught = sum(1 for r in results if r["status"] == "PASS_BUG_CAUGHT")
    live_unchanged = live_before == live_after
    return {
        "schema": "proofdojo_pcek_mutants.v1",
        "version": "1.0.0",
        "isolated_tempdir_only": True,
        "mutants_caught": caught,
        "mutants_total": len(results),
        "all_caught": caught == len(results),
        "live_repo_unchanged": live_unchanged,
        "live_targets_sha256": live_before,
        "passed": (caught == len(results)) and live_unchanged,
        "cases": results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run isolated TempDir mutants m13..m18 for ProofDojo PCEK."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Read-only check comparing live TempDir run to artifacts/pcek_mutant_receipt.json.",
    )
    ns = parser.parse_args(argv)

    receipt = run_all_pcek_mutants(REPO_ROOT)
    receipt_path = REPO_ROOT / "artifacts" / "pcek_mutant_receipt.json"

    if ns.check:
        if not receipt_path.is_file():
            print("FAIL: missing artifacts/pcek_mutant_receipt.json", file=sys.stderr)
            return 1
        disk = json.loads(receipt_path.read_text(encoding="utf-8"))
        if disk != receipt:
            print("FAIL: pcek_mutant_receipt.json drift detected", file=sys.stderr)
            return 1
        print(json.dumps(receipt, indent=2))
        return 0 if receipt["passed"] else 1

    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(receipt, indent=2))
    return 0 if receipt["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
