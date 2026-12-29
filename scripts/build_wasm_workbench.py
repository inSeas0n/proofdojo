#!/usr/bin/env python3
"""Offline builder, pin writer & zero-CDN HTML5 workbench embedder for `pcek_wasm.wasm`.

Compiles `rust_kernel/crates/pcek_wasm` for `wasm32-unknown-unknown --release --offline`
(zero external Rust crates, `#![forbid(unsafe_code)]` core, zero unsafe blocks in WASM shim),
writes/verifies `artifacts/wasm_kernel_pin.json` (bytes + SHA-256 + exported functions), and
embeds/verifies the base64 `.wasm` binary inside `assets/proofdojo_interactive_lab.html`.

Usage:
    python -B scripts/build_wasm_workbench.py          # Build, write pin JSON & embed in HTML
    python -B scripts/build_wasm_workbench.py --check  # Read-only drift detection
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
HTML_PATH = REPO_ROOT / "assets" / "proofdojo_interactive_lab.html"
PIN_PATH = REPO_ROOT / "artifacts" / "wasm_kernel_pin.json"
START_MARKER = "/* PCEK_WASM_EMBED_START */"
END_MARKER = "/* PCEK_WASM_EMBED_END */"

NODE_EXPORT_LISTER = (
    "const fs=require('node:fs');"
    "const m=new WebAssembly.Module(fs.readFileSync(process.argv[1]));"
    "const ex=WebAssembly.Module.exports(m)"
    ".filter(e=>e.kind==='function').map(e=>e.name).sort();"
    "console.log(JSON.stringify(ex));"
)


def _base_env() -> dict[str, str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["PYTHONUTF8"] = "1"
    env["CARGO_NET_OFFLINE"] = "true"
    return env


def _audit_rust_safety(root: Path) -> None:
    core_lib = (root / "rust_kernel" / "crates" / "pcek_core" / "src" / "lib.rs").read_text("utf-8")
    cli_main = (root / "rust_kernel" / "crates" / "pcek_cli" / "src" / "main.rs").read_text("utf-8")
    wasm_lib = (root / "rust_kernel" / "crates" / "pcek_wasm" / "src" / "lib.rs").read_text("utf-8")
    if "#![forbid(unsafe_code)]" not in core_lib:
        raise RuntimeError("Missing #![forbid(unsafe_code)] in pcek_core/src/lib.rs")
    if "#![forbid(unsafe_code)]" not in cli_main:
        raise RuntimeError("Missing #![forbid(unsafe_code)] in pcek_cli/src/main.rs")
    if re.search(r"\bunsafe\s*\{", wasm_lib):
        raise RuntimeError("Forbidden unsafe block detected in pcek_wasm/src/lib.rs")


def build_wasm_and_pin(root: Path) -> tuple[bytes, dict[str, Any]]:
    _audit_rust_safety(root)
    env = _base_env()
    res = subprocess.run(
        [sys.executable, "-B", str(root / "rust_kernel" / "build_wasm.py")],
        cwd=str(root),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(f"build_wasm.py failed:\n{res.stdout}\n{res.stderr}")
    meta = json.loads(res.stdout)
    wasm_path = (
        root / "rust_kernel" / "target" / "wasm32-unknown-unknown" / "release" / "pcek_wasm.wasm"
    )
    data = wasm_path.read_bytes()
    sha = hashlib.sha256(data).hexdigest()
    if len(data) != int(meta["bytes"]) or sha != str(meta["sha256"]):
        raise RuntimeError("Compiled WASM metadata mismatch")

    ex_res = subprocess.run(
        ["node", "-e", NODE_EXPORT_LISTER, str(wasm_path)],
        cwd=str(root),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if ex_res.returncode != 0:
        raise RuntimeError(f"Node WASM export inspection failed:\n{ex_res.stderr}")
    exports = json.loads(ex_res.stdout)

    pin: dict[str, Any] = {
        "schema": "proofdojo_wasm_kernel_pin.v1",
        "artifact": "pcek_wasm.wasm",
        "target": "wasm32-unknown-unknown",
        "profile": "release",
        "offline": True,
        "zero_external_crates": True,
        "forbid_unsafe_core": True,
        "zero_unsafe_blocks_wasm": True,
        "bytes": len(data),
        "sha256": sha,
        "sha256_prefix": sha[:16],
        "exports_count": len(exports),
        "exports": exports,
        "embedded_html_path": "assets/proofdojo_interactive_lab.html",
    }
    return data, pin


def make_embed_block(data: bytes, sha: str) -> str:
    b64 = base64.b64encode(data).decode("ascii")
    return (
        f"{START_MARKER}\n"
        f"const PCEK_WASM_BYTES = {len(data)};\n"
        f'const PCEK_WASM_SHA256 = "{sha}";\n'
        f'const PCEK_WASM_B64 = "{b64}";\n'
        f"{END_MARKER}"
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Build pcek_wasm.wasm offline, write/check artifacts/wasm_kernel_pin.json, and embed into HTML."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Read-only drift detection against artifacts/wasm_kernel_pin.json and embedded HTML.",
    )
    ns = parser.parse_args(argv)

    data, pin = build_wasm_and_pin(REPO_ROOT)
    sha = str(pin["sha256"])
    html = HTML_PATH.read_text(encoding="utf-8")
    pattern = re.compile(
        re.escape(START_MARKER) + r".*?" + re.escape(END_MARKER), flags=re.DOTALL
    )
    match = pattern.search(html)
    if not match:
        print(
            f"FAIL: sentinel markers {START_MARKER} .. {END_MARKER} not found in HTML",
            file=sys.stderr,
        )
        return 1

    expected_block = make_embed_block(data, sha)
    pin_serialized = json.dumps(pin, indent=2) + "\n"

    if ns.check:
        if not PIN_PATH.is_file():
            print("FAIL: missing artifacts/wasm_kernel_pin.json", file=sys.stderr)
            return 1
        if PIN_PATH.read_text(encoding="utf-8") != pin_serialized:
            print("FAIL: artifacts/wasm_kernel_pin.json drift detected", file=sys.stderr)
            return 1
        if match.group(0) != expected_block:
            print("FAIL: embedded pcek_wasm.wasm in HTML is out of sync", file=sys.stderr)
            return 1
        m_b64 = re.search(r'const PCEK_WASM_B64 = "([A-Za-z0-9+/=]+)";', match.group(0))
        if not m_b64 or base64.b64decode(m_b64.group(1)) != data:
            print("FAIL: base64 round-trip mismatch in HTML", file=sys.stderr)
            return 1
        print(json.dumps({"synced": True, **pin}, indent=2))
        return 0

    PIN_PATH.write_text(pin_serialized, encoding="utf-8", newline="\n")
    updated = html[: match.start()] + expected_block + html[match.end() :]
    HTML_PATH.write_text(updated, encoding="utf-8", newline="\n")
    print(json.dumps({"embedded": True, **pin}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
