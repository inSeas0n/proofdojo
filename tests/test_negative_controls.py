"""Kernel Negative-Control Verification: all 26 `lean/neg/neg_*.lean` files MUST fail Lean 4.37.0."""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
NEG_DIR = LEAN_DIR / "neg"


def test_all_twenty_six_lean_negative_controls_fail_closed() -> None:
    neg_files = sorted(NEG_DIR.glob("neg_*.lean"))
    assert len(neg_files) == 26, f"Expected 26 negative controls, found {len(neg_files)}"

    env = dict(os.environ)
    env["ELAN_NO_UPDATE"] = "1"
    for nf in neg_files:
        proc = subprocess.run(
            ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(nf)],
            cwd=str(LEAN_DIR),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode != 0, f"NEGATIVE CONTROL UNEXPECTEDLY COMPILED: {nf.name}"
