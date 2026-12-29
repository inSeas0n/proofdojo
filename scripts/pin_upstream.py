#!/usr/bin/env python3
"""Programmatic real-code upstream & ConstellationCore v4.0.0 SHA-256 pinner for ProofDojo v0.4.0.

Pins & verifies:
  - ZcashFoundation/frost (frost-core/v3.0.0, MIT OR Apache-2.0, RFC 9591; 20 files)
  - openmls/openmls (0.10.0-rc.1, MIT, RFC 9420; 27 files)
  - Linux security/landlock UAPI <linux/landlock.h> (GPL-2.0 WITH Linux-syscall-note, WSL2 6.18.58; 1 file)
  - ConstellationCoreSingle.lean v4.0.0 (52-pillar vendored canon pinned in artifacts/constellation_core_pin.json,
    verified read-only and excluded from Tier-1 Dual-TCB)
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

EXPECTED_FROST_SHA = "2016e44ba4a4757a996300350063b937a2ad33e8"
EXPECTED_FROST_TAG = "frost-core/v3.0.0"
EXPECTED_OPENMLS_SHA = "a5570bdc75b07a8a35a870eceea53704c1d5bc1b"

FROST_CORE_FILES = (
    "Cargo.toml",
    "frost-core/Cargo.toml",
    "frost-core/src/lib.rs",
    "frost-core/src/error.rs",
    "frost-core/src/identifier.rs",
    "frost-core/src/keys.rs",
    "frost-core/src/keys/dkg.rs",
    "frost-core/src/keys/refresh.rs",
    "frost-core/src/keys/repairable.rs",
    "frost-core/src/round1.rs",
    "frost-core/src/round2.rs",
    "frost-core/src/batch.rs",
    "frost-core/src/scalar_mul.rs",
    "frost-core/src/serialization.rs",
    "frost-core/src/signature.rs",
    "frost-core/src/signing_key.rs",
    "frost-core/src/traits.rs",
    "frost-core/src/verifying_key.rs",
    "frost-ed25519/Cargo.toml",
    "frost-ed25519/src/lib.rs",
)

OPENMLS_CORE_FILES = (
    "Cargo.toml",
    "openmls/Cargo.toml",
    "openmls/src/lib.rs",
    "openmls/src/storage.rs",
    "openmls/src/binary_tree/array_representation/diff.rs",
    "openmls/src/ciphersuite/mod.rs",
    "openmls/src/ciphersuite/mac.rs",
    "openmls/src/treesync/mod.rs",
    "openmls/src/treesync/diff.rs",
    "openmls/src/treesync/treekem.rs",
    "openmls/src/treesync/hashes.rs",
    "openmls/src/treesync/node.rs",
    "openmls/src/tree/secret_tree.rs",
    "openmls/src/extensions/mod.rs",
    "openmls/src/extensions/codec.rs",
    "openmls/src/extensions/extension_in.rs",
    "openmls/src/framing/mod.rs",
    "openmls/src/framing/codec.rs",
    "openmls/src/framing/validation.rs",
    "openmls/src/framing/mls_auth_content_in.rs",
    "openmls/src/framing/private_message_in.rs",
    "openmls/src/framing/public_message_in.rs",
    "openmls/src/framing/message_in.rs",
    "openmls/src/group/mod.rs",
    "openmls/src/group/group_context.rs",
    "openmls/src/group/mls_group/processing.rs",
    "openmls/src/group/mls_group/staged_commit.rs",
)


def lf_sha256(path: Path) -> str:
    data = path.read_bytes().replace(b"\r\n", b"\n")
    return hashlib.sha256(data).hexdigest()


def parse_toml_field(path: Path, key: str) -> str:
    txt = path.read_text(encoding="utf-8")
    m = re.search(rf'^{re.escape(key)}\s*=\s*"([^"]+)"', txt, flags=re.MULTILINE)
    if not m:
        raise ValueError(f"Could not find {key} in {path}")
    return m.group(1)


def probe_wsl_landlock() -> dict[str, Any]:
    """Query WSL2 Linux kernel version, Landlock ABI version, and <linux/landlock.h> LF SHA-256."""
    cmd = [
        "wsl",
        "-e",
        "bash",
        "-lc",
        (
            "python3 -c 'import ctypes, hashlib, json, platform, pathlib; "
            "p = pathlib.Path(\"/usr/include/linux/landlock.h\"); "
            "raw = p.read_bytes().replace(b\"\\r\\n\", b\"\\n\"); "
            "libc = ctypes.CDLL(None); "
            "abi = int(libc.syscall(444, 0, 0, 1)); "
            "print(json.dumps({\"kernel_release\": platform.release(), "
            "\"landlock_abi_version\": abi, "
            "\"uapi_header\": \"/usr/include/linux/landlock.h\", "
            "\"uapi_header_sha256\": hashlib.sha256(raw).hexdigest(), "
            "\"uapi_header_bytes\": len(raw)}))'"
        ),
    ]
    out = subprocess.check_output(cmd, text=True, timeout=20).strip()
    info: dict[str, Any] = json.loads(out)
    return {
        "upstream_repo": "https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git",
        "subsystem": "security/landlock",
        "kernel_release": info["kernel_release"],
        "landlock_abi_version": info["landlock_abi_version"],
        "license": "GPL-2.0-only (UAPI header: GPL-2.0 WITH Linux-syscall-note)",
        "uapi_header": info["uapi_header"],
        "uapi_header_sha256": info["uapi_header_sha256"],
        "uapi_header_bytes": info["uapi_header_bytes"],
    }


def verify_constellation_core_pin(root: Path) -> dict[str, Any]:
    """Read-only verification of main's 52-pillar ConstellationCoreSingle.lean pin."""
    core_path = root / "artifacts" / "constellation_core_pin.json"
    pin = json.loads(core_path.read_text(encoding="utf-8"))
    vendor_path = root / pin["vendored_path"]
    if not vendor_path.is_file():
        raise FileNotFoundError(f"Missing vendored ConstellationCoreSingle.lean: {vendor_path}")
    raw = vendor_path.read_bytes()
    if b"\r\n" in raw:
        raise ValueError("Vendored ConstellationCoreSingle.lean must be LF-only")
    actual_sha = hashlib.sha256(raw).hexdigest()
    actual_bytes = len(raw)
    if actual_sha != pin["sha256"]:
        raise ValueError(
            f"ConstellationCore SHA mismatch: got {actual_sha}, expected {pin['sha256']}"
        )
    if actual_bytes != int(pin["bytes"]):
        raise ValueError(
            f"ConstellationCore byte size mismatch: got {actual_bytes}, expected {pin['bytes']}"
        )
    return pin


def build_upstream_pin(root: Path) -> dict[str, Any]:
    frost_dir = root / "third_party" / "frost"
    openmls_dir = root / "third_party" / "openmls"
    if not frost_dir.is_dir():
        raise FileNotFoundError(f"Missing read-only upstream checkout: {frost_dir}")
    if not openmls_dir.is_dir():
        raise FileNotFoundError(f"Missing read-only upstream checkout: {openmls_dir}")

    frost_sha = subprocess.check_output(
        ["git", "-C", str(frost_dir), "rev-parse", "HEAD"], text=True
    ).strip()
    if frost_sha != EXPECTED_FROST_SHA:
        raise ValueError(f"FROST SHA mismatch: got {frost_sha}, expected {EXPECTED_FROST_SHA}")

    openmls_sha = subprocess.check_output(
        ["git", "-C", str(openmls_dir), "rev-parse", "HEAD"], text=True
    ).strip()
    if openmls_sha != EXPECTED_OPENMLS_SHA:
        raise ValueError(
            f"OpenMLS SHA mismatch: got {openmls_sha}, expected {EXPECTED_OPENMLS_SHA}"
        )

    frost_hashes: dict[str, str] = {}
    for rel in FROST_CORE_FILES:
        fp = frost_dir / rel
        if not fp.is_file():
            raise FileNotFoundError(f"Missing FROST core file: {rel}")
        frost_hashes[rel] = lf_sha256(fp)

    openmls_hashes: dict[str, str] = {}
    for rel in OPENMLS_CORE_FILES:
        fp = openmls_dir / rel
        if not fp.is_file():
            raise FileNotFoundError(f"Missing OpenMLS core file: {rel}")
        openmls_hashes[rel] = lf_sha256(fp)

    landlock_pin = probe_wsl_landlock()

    return {
        "schema_version": "2.0.0",
        "project": "ProofDojo",
        "project_version": "0.4.0",
        "targets": {
            "frost": {
                "upstream_repo": "https://github.com/ZcashFoundation/frost",
                "release_tag": EXPECTED_FROST_TAG,
                "commit_sha": frost_sha,
                "license": parse_toml_field(frost_dir / "Cargo.toml", "license"),
                "files": list(FROST_CORE_FILES),
                "file_sha256": frost_hashes,
            },
            "openmls": {
                "upstream_repo": "https://github.com/openmls/openmls",
                "branch_anchor": "main",
                "crate_version": parse_toml_field(openmls_dir / "openmls/Cargo.toml", "version"),
                "commit_sha": openmls_sha,
                "license": parse_toml_field(openmls_dir / "openmls/Cargo.toml", "license"),
                "files": list(OPENMLS_CORE_FILES),
                "file_sha256": openmls_hashes,
            },
            "linux_landlock": landlock_pin,
        },
        "total_pinned_files": len(FROST_CORE_FILES) + len(OPENMLS_CORE_FILES) + 1,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Pin or verify ProofDojo v0.4.0 real-code upstream SHA-256s."
    )
    parser.add_argument(
        "--verify", action="store_true", help="Verify written pin JSONs match live disk."
    )
    ns = parser.parse_args(argv)

    root = Path(__file__).resolve().parent.parent
    art = root / "artifacts"
    art.mkdir(parents=True, exist_ok=True)
    up_path = art / "upstream_pin.json"

    upstream_pin = build_upstream_pin(root)
    core_pin = verify_constellation_core_pin(root)
    if ns.verify:
        disk_up = json.loads(up_path.read_text(encoding="utf-8"))
        assert disk_up == upstream_pin, "upstream_pin.json drift detected!"
        print(
            json.dumps(
                {
                    "verified": True,
                    "frost_sha": upstream_pin["targets"]["frost"]["commit_sha"],
                    "openmls_sha": upstream_pin["targets"]["openmls"]["commit_sha"],
                    "landlock_kernel": upstream_pin["targets"]["linux_landlock"]["kernel_release"],
                    "landlock_abi": upstream_pin["targets"]["linux_landlock"][
                        "landlock_abi_version"
                    ],
                    "total_pinned_files": upstream_pin["total_pinned_files"],
                    "core_pillars": core_pin["pillars_count"],
                    "core_sha": core_pin["sha256"],
                },
                indent=2,
            )
        )
        return 0

    up_path.write_text(json.dumps(upstream_pin, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(
        json.dumps(
            {
                "written": True,
                "frost_sha": upstream_pin["targets"]["frost"]["commit_sha"],
                "openmls_sha": upstream_pin["targets"]["openmls"]["commit_sha"],
                "landlock_kernel": upstream_pin["targets"]["linux_landlock"]["kernel_release"],
                "landlock_abi": upstream_pin["targets"]["linux_landlock"]["landlock_abi_version"],
                "total_pinned_files": upstream_pin["total_pinned_files"],
                "core_pillars": core_pin["pillars_count"],
                "core_sha": core_pin["sha256"],
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
