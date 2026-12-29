#!/usr/bin/env python3
"""Offline builder & zero-CDN HTML5 embedder for `pcek_wasm.wasm`.

Builds `rust_kernel/target/wasm32-unknown-unknown/release/pcek_wasm.wasm` offline via
`rust_kernel/build_wasm.py`, base64-encodes the exact `.wasm` binary, and embeds it
(alongside exact `PCEK_WASM_BYTES` and `PCEK_WASM_SHA256`) between sentinel markers in
`assets/proofdojo_interactive_lab.html`.

Usage:
    python scripts/embed_pcek_wasm.py          # Build & embed into HTML
    python scripts/embed_pcek_wasm.py --check  # Read-only sync verification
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

REPO_ROOT = Path(__file__).resolve().parent.parent
HTML_PATH = REPO_ROOT / "assets" / "proofdojo_interactive_lab.html"
START_MARKER = "/* PCEK_WASM_EMBED_START */"
END_MARKER = "/* PCEK_WASM_EMBED_END */"


def build_wasm_bytes(root: Path) -> tuple[bytes, str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["PYTHONUTF8"] = "1"
    env["CARGO_NET_OFFLINE"] = "true"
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
        raise RuntimeError("WASM metadata mismatch against compiled binary")
    return data, sha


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
    parser = argparse.ArgumentParser(description="Embed or verify pcek_wasm.wasm in interactive HTML.")
    parser.add_argument(
        "--check",
        action="store_true",
        help="Read-only check verifying embedded .wasm matches compiled pcek_wasm.wasm.",
    )
    ns = parser.parse_args(argv)

    data, sha = build_wasm_bytes(REPO_ROOT)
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
    if ns.check:
        if match.group(0) != expected_block:
            print("FAIL: embedded pcek_wasm.wasm in HTML is out of sync", file=sys.stderr)
            return 1
        # Decode base64 back out to verify exact byte-for-byte match
        m_b64 = re.search(r'const PCEK_WASM_B64 = "([A-Za-z0-9+/=]+)";', match.group(0))
        if not m_b64 or base64.b64decode(m_b64.group(1)) != data:
            print("FAIL: base64 round-trip mismatch in HTML", file=sys.stderr)
            return 1
        print(
            json.dumps(
                {
                    "synced": True,
                    "wasm_bytes": len(data),
                    "wasm_sha256": sha,
                    "html_path": "assets/proofdojo_interactive_lab.html",
                },
                indent=2,
            )
        )
        return 0

    updated = html[: match.start()] + expected_block + html[match.end() :]
    HTML_PATH.write_text(updated, encoding="utf-8", newline="\n")
    print(
        json.dumps(
            {
                "embedded": True,
                "wasm_bytes": len(data),
                "wasm_sha256": sha,
                "html_path": "assets/proofdojo_interactive_lab.html",
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
