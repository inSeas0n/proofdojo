"""PCAB v1 / CTL v1 (RFC-6962) & KeyWi Optical Proof Stamp Emitter/Verifier for ProofDojo v1.2.0.

Pure Python stdlib-only (zero external dependencies, strictly deterministic LF-only outputs):
  - Bit-exact RFC-6962 `0x00`/`0x01` Merkle tree & inclusion/consistency proof verification
    matching `connectome_2027_stage0/pcab_ctl.py` and `connectome_2027_fabric/vericard/ctl_sth.go`.
  - Exact 60-byte `CTL1-STH-V1\x00` Signed Tree Head preimage encoder.
  - Zero-CDN, zero-timestamp A2 hexagonal-lattice KeyWi SVG mastery stamp emitter & fail-closed
    tamper-evident verifier with Wall-W4 embargo & ACADEMY_OPEN split firewall enforcement.
"""

from __future__ import annotations

import hashlib
import hmac
import json
import re
import struct
import xml.etree.ElementTree as ET
from collections.abc import Mapping, Sequence
from collections.abc import Set as AbstractSet
from typing import Any

from proofdojo.engine import CURRICULUM_DAG, MASTERY_RECEIPT_SCHEMA, verify_mastery_receipt
from proofdojo.horizon_pedagogy import (
    ALLOWED_SPLITS,
    DEFAULT_EMBARGOED_REPOS,
    EMBARGO_LEDGER_STATUS,
    FORBIDDEN_SPLITS,
)

LEAF_PREFIX = b"\x00"
NODE_PREFIX = b"\x01"
STH_DOMAIN_TAG = b"CTL1-STH-V1\x00"  # exact 12 bytes
KEYWI_MAGIC = b"KW"  # 0x4B 0x57
KEYWI_VERSION = 1
KEYWI_INTEGRITY_TAG = b"PROOFDOJO-KEYWI-V1\x00"
MASTERY_PCAB_SCHEMA = "proofdojo.keywi.mastery.v1"
MASTERY_DIGEST_TAG = b"PROOFDOJO-MASTERY-DIGEST-V1\x00"
SVG_XMLNS = "http://www.w3.org/2000/svg"

KEYWI_PALETTE: tuple[str, ...] = (
    "#0F172A",
    "#1E3A8A",
    "#1D4ED8",
    "#2563EB",
    "#0D9488",
    "#059669",
    "#16A34A",
    "#65A30D",
    "#CA8A04",
    "#EA580C",
    "#DC2626",
    "#E11D48",
    "#9333EA",
    "#7C3AED",
    "#4F46E5",
    "#475569",
)

_SAFE_SLUG_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:-]{0,127}$")
_LOWER_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_LOWER_HEX_EVEN_RE = re.compile(r"^(?:[0-9a-f]{2})+$")
_FORBIDDEN_SVG_TAGS = frozenset(
    {
        "script",
        "image",
        "foreignobject",
        "iframe",
        "object",
        "embed",
        "link",
        "style",
        "a",
        "use",
    }
)
_EXTERNAL_URL_RE = re.compile(
    r"(?:https?://|ftp://|javascript:|data:|xlink:href|(?<![a-z])href\s*=|url\s*\()",
    re.IGNORECASE,
)


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic UTF-8 canonical JSON encoding matching connectome_2027_stage0/pcab_ctl.py."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def ctl_leaf_hash(obj_or_bytes: Mapping[str, Any] | bytes | bytearray) -> bytes:
    """RFC-6962 §2.1 domain-separated leaf hash: SHA-256(0x00 || raw)."""
    if isinstance(obj_or_bytes, Mapping):
        raw = canonical_json_bytes(dict(obj_or_bytes))
    elif isinstance(obj_or_bytes, (bytes, bytearray)):
        raw = bytes(obj_or_bytes)
    else:
        raise TypeError(f"Expected Mapping or bytes, got {type(obj_or_bytes).__name__}")
    return hashlib.sha256(LEAF_PREFIX + raw).digest()


def ctl_node_hash(left: bytes, right: bytes) -> bytes:
    """RFC-6962 §2.1 domain-separated internal node hash: SHA-256(0x01 || left || right)."""
    if not isinstance(left, (bytes, bytearray)) or len(left) != 32:
        raise ValueError("left digest must be exactly 32 bytes")
    if not isinstance(right, (bytes, bytearray)) or len(right) != 32:
        raise ValueError("right digest must be exactly 32 bytes")
    return hashlib.sha256(NODE_PREFIX + bytes(left) + bytes(right)).digest()


def largest_power_of_two_less_than(n: int) -> int:
    """Return largest power of 2 strictly less than n (requires n > 1)."""
    if isinstance(n, bool) or not isinstance(n, int) or n <= 1:
        raise ValueError(f"n must be an integer > 1, got {n!r}")
    return 1 << ((n - 1).bit_length() - 1)


def _coerce_digest32(val: bytes | bytearray | str) -> bytes | None:
    if isinstance(val, (bytes, bytearray)):
        raw = bytes(val)
        return raw if len(raw) == 32 else None
    if isinstance(val, str):
        if len(val) != 64:
            return None
        try:
            raw = bytes.fromhex(val)
        except ValueError:
            return None
        return raw if len(raw) == 32 else None
    return None


def ctl_merkle_root(leaf_hashes: Sequence[bytes]) -> bytes:
    """Compute RFC-6962 Merkle Tree Hash MTH(D[n]) over pre-hashed 32-byte leaves."""
    n = len(leaf_hashes)
    if n == 0:
        return hashlib.sha256(b"").digest()
    if n == 1:
        d = _coerce_digest32(leaf_hashes[0])
        if d is None:
            raise ValueError("leaf hash must be 32 bytes")
        return d
    k = largest_power_of_two_less_than(n)
    return ctl_node_hash(ctl_merkle_root(leaf_hashes[:k]), ctl_merkle_root(leaf_hashes[k:]))


def build_ctl_inclusion_proof(leaf_hashes: Sequence[bytes], index: int) -> list[bytes]:
    """Compute RFC-6962 §2.1.1 audit path PATH(index, D[n])."""
    n = len(leaf_hashes)
    if isinstance(index, bool) or not isinstance(index, int) or index < 0 or index >= n:
        raise IndexError(f"leaf index {index!r} out of range for tree_size={n}")
    if n == 1:
        return []
    k = largest_power_of_two_less_than(n)
    if index < k:
        return build_ctl_inclusion_proof(leaf_hashes[:k], index) + [ctl_merkle_root(leaf_hashes[k:])]
    return build_ctl_inclusion_proof(leaf_hashes[k:], index - k) + [ctl_merkle_root(leaf_hashes[:k])]


def verify_ctl_inclusion_proof(
    leaf_data: Mapping[str, Any] | bytes | bytearray,
    index: int,
    tree_size: int,
    proof: Sequence[bytes | str],
    expected_root: bytes | str,
) -> bool:
    """Verify RFC-6962 §2.1.3.2 Merkle inclusion proof offline in O(log N)."""
    if (
        isinstance(tree_size, bool)
        or not isinstance(tree_size, int)
        or isinstance(index, bool)
        or not isinstance(index, int)
        or tree_size <= 0
        or index < 0
        or index >= tree_size
    ):
        return False
    exp_root = _coerce_digest32(expected_root)
    if exp_root is None:
        return False
    try:
        r = ctl_leaf_hash(leaf_data)
    except (TypeError, ValueError):
        return False

    fn = index
    sn = tree_size - 1
    for p_item in proof:
        p = _coerce_digest32(p_item)
        if p is None or sn == 0:
            return False
        if (fn & 1) == 1 or fn == sn:
            r = ctl_node_hash(p, r)
            while (fn & 1) == 0 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            r = ctl_node_hash(r, p)
        fn >>= 1
        sn >>= 1
    return sn == 0 and hmac.compare_digest(r, exp_root)


def _subproof(m: int, leaf_hashes: Sequence[bytes], start_from_old_root: bool) -> list[bytes]:
    n = len(leaf_hashes)
    if m == n:
        return [] if start_from_old_root else [ctl_merkle_root(leaf_hashes)]
    k = largest_power_of_two_less_than(n)
    if m <= k:
        return _subproof(m, leaf_hashes[:k], start_from_old_root) + [ctl_merkle_root(leaf_hashes[k:])]
    return _subproof(m - k, leaf_hashes[k:], False) + [ctl_merkle_root(leaf_hashes[:k])]


def build_ctl_consistency_proof(
    leaf_hashes: Sequence[bytes], first_size: int, second_size: int
) -> list[bytes]:
    """Compute RFC-6962 §2.1.2 append-only consistency proof PROOF(first_size, D[second_size])."""
    if first_size <= 0 or second_size < first_size or second_size > len(leaf_hashes):
        raise ValueError(
            f"invalid consistency range first={first_size}, second={second_size}, n={len(leaf_hashes)}"
        )
    if first_size == second_size:
        return []
    return _subproof(first_size, leaf_hashes[:second_size], True)


def verify_ctl_consistency_proof(
    first_size: int,
    second_size: int,
    first_root: bytes | str,
    second_root: bytes | str,
    proof: Sequence[bytes | str],
) -> bool:
    """Verify RFC-6962 §2.1.4.2 append-only prefix consistency proof offline."""
    if first_size <= 0 or second_size < first_size:
        return False
    fr_exp = _coerce_digest32(first_root)
    sr_exp = _coerce_digest32(second_root)
    if fr_exp is None or sr_exp is None:
        return False
    if first_size == second_size:
        return len(proof) == 0 and hmac.compare_digest(fr_exp, sr_exp)
    if not proof:
        return False
    coerced_proof: list[bytes] = []
    for p_item in proof:
        p = _coerce_digest32(p_item)
        if p is None:
            return False
        coerced_proof.append(p)
    is_pow2 = (first_size & (first_size - 1)) == 0
    nodes = ([fr_exp] + coerced_proof) if is_pow2 else coerced_proof
    fn = first_size - 1
    sn = second_size - 1
    while (fn & 1) == 1:
        fn >>= 1
        sn >>= 1
    fr = nodes[0]
    sr = nodes[0]
    for c in nodes[1:]:
        if sn == 0:
            return False
        if (fn & 1) == 1 or fn == sn:
            fr = ctl_node_hash(c, fr)
            sr = ctl_node_hash(c, sr)
            while (fn & 1) == 0 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            sr = ctl_node_hash(sr, c)
        fn >>= 1
        sn >>= 1
    return (
        sn == 0
        and hmac.compare_digest(fr, fr_exp)
        and hmac.compare_digest(sr, sr_exp)
    )


def sth_preimage(tree_size: int, timestamp_utc: int, root_hex: str | bytes) -> bytes:
    """Encode exact 60-byte CTL1-STH-V1 signing preimage matching vericard/ctl_sth.go.

    Layout: STH_DOMAIN_TAG (12 B) || u64_be(tree_size) (8 B) || u64_be(timestamp_utc) (8 B) || root (32 B).
    """
    if isinstance(tree_size, bool) or not isinstance(tree_size, int) or not (1 <= tree_size <= 0xFFFFFFFFFFFFFFFF):
        raise ValueError(f"tree_size must be uint64 >= 1, got {tree_size!r}")
    if (
        isinstance(timestamp_utc, bool)
        or not isinstance(timestamp_utc, int)
        or not (0 <= timestamp_utc <= 0xFFFFFFFFFFFFFFFF)
    ):
        raise ValueError(f"timestamp_utc must be uint64 >= 0, got {timestamp_utc!r}")
    if isinstance(root_hex, str):
        if len(root_hex) != 64:
            raise ValueError("root_hex must be a 64-character hex string (32 bytes)")
        try:
            root = bytes.fromhex(root_hex)
        except ValueError as exc:
            raise ValueError("root_hex contains invalid hex characters") from exc
    elif isinstance(root_hex, (bytes, bytearray)):
        root = bytes(root_hex)
    else:
        raise TypeError(f"root_hex must be str or bytes, got {type(root_hex).__name__}")
    if len(root) != 32:
        raise ValueError(f"root must be 32 bytes, got {len(root)}")
    preimage = STH_DOMAIN_TAG + struct.pack(">QQ", tree_size, timestamp_utc) + root
    assert len(preimage) == 60
    return preimage


def _check_receipt_firewall(
    receipt: Mapping[str, Any],
    embargoed_repos: AbstractSet[str] = DEFAULT_EMBARGOED_REPOS,
) -> None:
    """Fail-closed Wall-W4 embargo & split check on mastery receipts."""
    if not isinstance(receipt, Mapping):
        raise TypeError("receipt must be a JSON object mapping")

    if "open_record_safe" in receipt and receipt["open_record_safe"] is not True:
        raise ValueError("Receipt rejected: open_record_safe must be True")
    if receipt.get("embargoed") is True or receipt.get("allow_public_release") is False:
        raise ValueError("Receipt rejected: explicitly embargoed")

    if "split" in receipt:
        raw_split = receipt["split"]
        if not isinstance(raw_split, str) or not raw_split.strip():
            raise ValueError("Receipt rejected: invalid split value")
        split = raw_split.strip()
        if split not in ALLOWED_SPLITS:
            if split in FORBIDDEN_SPLITS:
                raise ValueError(f"Receipt rejected: forbidden split {split!r}")
            raise ValueError(f"Receipt rejected: unrecognized split {split!r}")

    status = str(receipt.get("status") or "").strip()
    if status == EMBARGO_LEDGER_STATUS or "EMBARGO" in status.upper() or status in FORBIDDEN_SPLITS:
        raise ValueError(f"Receipt rejected: forbidden status {status!r}")

    embargoed_lower = sorted({str(r).strip().lower() for r in embargoed_repos if str(r).strip()})
    strings_to_scan: list[str] = []
    for key in ("repo", "source_repo", "lab_slug", "slug", "learner_id"):
        val = receipt.get(key)
        if isinstance(val, str) and val.strip():
            strings_to_scan.append(val.strip().lower())
    for seq_key in ("labs_passed", "tags"):
        seq_val = receipt.get(seq_key)
        if isinstance(seq_val, str) and seq_val.strip():
            strings_to_scan.append(seq_val.strip().lower())
        elif isinstance(seq_val, (list, tuple, set, frozenset)):
            for elem in seq_val:
                if isinstance(elem, str) and elem.strip():
                    strings_to_scan.append(elem.strip().lower())

    for cand in strings_to_scan:
        for emb in embargoed_lower:
            if cand == emb or emb in cand:
                raise ValueError(f"Wall-W4 embargo firewall rejected receipt referencing {emb!r}")


def _validate_safe_slug(slug: str) -> str:
    if not isinstance(slug, str) or not _SAFE_SLUG_RE.match(slug):
        raise ValueError(
            f"lab_slug must match {_SAFE_SLUG_RE.pattern} (1..128 safe ASCII chars), got {slug!r}"
        )
    return slug


def _labs_from_mask(mask: int) -> list[str]:
    slugs: list[str] = []
    for node in CURRICULUM_DAG:
        bit = 1 << (node.id - 1)
        if (mask & bit) != 0:
            slugs.append(node.slug)
    return slugs


def build_mastery_pcab(
    receipt: Mapping[str, Any],
    *,
    embargoed_repos: AbstractSet[str] = DEFAULT_EMBARGOED_REPOS,
) -> dict[str, Any]:
    """Construct canonical deterministic proofdojo.keywi.mastery.v1 PCAB payload (fail-closed)."""
    _check_receipt_firewall(receipt, embargoed_repos=embargoed_repos)

    if receipt.get("schema") == MASTERY_RECEIPT_SCHEMA:
        vrep = verify_mastery_receipt(dict(receipt))
        if not vrep["valid"]:
            raise ValueError(f"Invalid ProofDojo mastery receipt: {vrep['errors']}")
        labs_mask = int(receipt["completed_labs_mask"])
        pass_count = labs_mask.bit_count()
        labs_passed = _labs_from_mask(labs_mask)
        lab_slug = f"mastery-mask-0x{labs_mask:04x}"
        return {
            "schema": MASTERY_PCAB_SCHEMA,
            "split": "ACADEMY_OPEN",
            "open_record_safe": True,
            "lab_slug": lab_slug,
            "labs_passed": labs_passed,
            "pass_count": pass_count,
            "learner_id": str(receipt["learner_id"]),
            "mastery_digest": str(receipt["receipt_sha256"]),
            "source_receipt_schema": MASTERY_RECEIPT_SCHEMA,
            "source_merkle_leaf_sha256": str(receipt["merkle_leaf_sha256"]),
        }

    raw_labs_passed = receipt.get("labs_passed")
    labs_passed_clean: list[str] = []
    if raw_labs_passed is not None:
        if not isinstance(raw_labs_passed, (list, tuple)) or len(raw_labs_passed) == 0:
            raise ValueError("labs_passed must be a non-empty list of lab slugs")
        labs_passed_clean = sorted({_validate_safe_slug(str(x)) for x in raw_labs_passed})

    raw_slug = receipt.get("lab_slug")
    if raw_slug is not None:
        lab_slug = _validate_safe_slug(str(raw_slug))
        if not labs_passed_clean:
            labs_passed_clean = [lab_slug]
    elif labs_passed_clean:
        lab_slug = (
            labs_passed_clean[0]
            if len(labs_passed_clean) == 1
            else f"bundle-{len(labs_passed_clean)}-{labs_passed_clean[0]}"[:128]
        )
        lab_slug = _validate_safe_slug(lab_slug)
    else:
        raise ValueError("Receipt must specify 'lab_slug' or non-empty 'labs_passed'")

    raw_pass_count = receipt.get("pass_count")
    if raw_pass_count is None:
        pass_count = len(labs_passed_clean)
    else:
        if isinstance(raw_pass_count, bool) or not isinstance(raw_pass_count, int):
            raise ValueError(f"pass_count must be an integer, got {raw_pass_count!r}")
        pass_count = raw_pass_count
    if not (1 <= pass_count <= 0xFFFF):
        raise ValueError(f"pass_count must be in [1..65535], got {pass_count}")

    learner_id = str(receipt.get("learner_id") or "anonymous-learner").strip()
    if not _SAFE_SLUG_RE.match(learner_id):
        raise ValueError(f"Invalid learner_id: {learner_id!r}")

    raw_digest = receipt.get("mastery_digest") or receipt.get("receipt_sha256")
    if raw_digest is not None:
        if not isinstance(raw_digest, str) or not _LOWER_HEX64_RE.match(raw_digest):
            raise ValueError("mastery_digest must be a 64-character lowercase hex string")
        mastery_digest = raw_digest
    else:
        digest_basis = {
            "lab_slug": lab_slug,
            "labs_passed": labs_passed_clean,
            "learner_id": learner_id,
            "pass_count": pass_count,
        }
        mastery_digest = hashlib.sha256(
            MASTERY_DIGEST_TAG + canonical_json_bytes(digest_basis)
        ).hexdigest()

    return {
        "schema": MASTERY_PCAB_SCHEMA,
        "split": "ACADEMY_OPEN",
        "open_record_safe": True,
        "lab_slug": lab_slug,
        "labs_passed": labs_passed_clean,
        "pass_count": pass_count,
        "learner_id": learner_id,
        "mastery_digest": mastery_digest,
    }


def _pack_keywi_mastery_payload(lab_slug: str, pass_count: int, leaf_hash: bytes) -> tuple[bytes, bytes]:
    """Pack binary KeyWi mastery payload and return (full_payload, integrity_tag)."""
    slug_bytes = lab_slug.encode("ascii")
    if not (1 <= len(slug_bytes) <= 128):
        raise ValueError(f"lab_slug length out of bounds: {len(slug_bytes)}")
    if not (1 <= pass_count <= 0xFFFF):
        raise ValueError(f"pass_count out of uint16 range: {pass_count}")
    if len(leaf_hash) != 32:
        raise ValueError("leaf_hash must be 32 bytes")

    header_and_leaf = (
        KEYWI_MAGIC
        + struct.pack(">BHH", KEYWI_VERSION, pass_count, len(slug_bytes))
        + slug_bytes
        + leaf_hash
    )
    integrity_tag = hashlib.sha256(KEYWI_INTEGRITY_TAG + header_and_leaf).digest()
    return header_and_leaf + integrity_tag, integrity_tag


def _expected_svg_texts(lab_slug: str, pass_count: int, leaf_hex: str, payload_len: int) -> tuple[str, str]:
    title = f"KEYWI-MASTERY v1 · {lab_slug} · {pass_count} PASS"
    subtitle = f"CTL {leaf_hex[:16]}... · {payload_len} B · ACADEMY_OPEN"
    return title, subtitle


def emit_keywi_mastery_stamp(
    receipt: Mapping[str, Any],
    *,
    embargoed_repos: AbstractSet[str] = DEFAULT_EMBARGOED_REPOS,
) -> str:
    """Emit a strictly deterministic, LF-only, zero-CDN A2 hexagonal-lattice KeyWi SVG stamp."""
    pcab = build_mastery_pcab(receipt, embargoed_repos=embargoed_repos)
    lab_slug = str(pcab["lab_slug"])
    pass_count = int(pcab["pass_count"])
    leaf_hash = ctl_leaf_hash(pcab)
    leaf_hex = leaf_hash.hex()
    payload, _ = _pack_keywi_mastery_payload(lab_slug, pass_count, leaf_hash)
    payload_hex = payload.hex()

    nibbles: list[int] = []
    for b in payload:
        nibbles.append((b >> 4) & 0x0F)
        nibbles.append(b & 0x0F)

    cols = 28
    rows = (len(nibbles) + cols - 1) // cols
    r = 6.0
    dx = 11.2
    dy = 9.8
    width = int(cols * dx + 42)
    height = int(rows * dy + 86)

    meta_json = canonical_json_bytes(
        {
            "schema": MASTERY_PCAB_SCHEMA,
            "version": KEYWI_VERSION,
            "split": "ACADEMY_OPEN",
            "open_record_safe": True,
            "lab_slug": lab_slug,
            "pass_count": pass_count,
            "leaf_hash": leaf_hex,
            "mastery_digest": pcab["mastery_digest"],
        }
    ).decode("ascii")

    title_text, subtitle_text = _expected_svg_texts(lab_slug, pass_count, leaf_hex, len(payload))

    lines: list[str] = [
        (
            f'<svg xmlns="{SVG_XMLNS}" viewBox="0 0 {width} {height}" '
            f'width="{width}" height="{height}" '
            f'data-keywi-version="{KEYWI_VERSION}" '
            f'data-keywi-label="{lab_slug}" '
            f'data-keywi-passes="{pass_count}" '
            f'data-keywi-leaf="{leaf_hex}" '
            f'data-keywi-hex="{payload_hex}">'
        ),
        f"<metadata>{meta_json}</metadata>",
        f'<rect width="{width}" height="{height}" rx="14" fill="#FFFFFF" stroke="#E2E8F0" stroke-width="1.5"/>',
        (
            '<circle cx="16" cy="16" r="5" fill="#1D4ED8"/>'
            '<circle cx="16" cy="16" r="2.2" fill="#FFFFFF"/>'
            f'<circle cx="{width - 16}" cy="16" r="5" fill="#059669"/>'
            f'<circle cx="{width - 16}" cy="16" r="2.2" fill="#FFFFFF"/>'
            f'<circle cx="16" cy="{height - 52}" r="5" fill="#EA580C"/>'
            f'<circle cx="16" cy="{height - 52}" r="2.2" fill="#FFFFFF"/>'
        ),
    ]

    poly_parts: list[str] = []
    for idx, nib in enumerate(nibbles):
        row = idx // cols
        col = idx % cols
        cx = 24.0 + col * dx + (dx / 2.0 if row % 2 == 1 else 0.0)
        cy = 28.0 + row * dy
        pts = (
            f"{cx:.1f},{cy - r * 0.86:.1f} "
            f"{cx + r * 0.75:.1f},{cy - r * 0.43:.1f} "
            f"{cx + r * 0.75:.1f},{cy + r * 0.43:.1f} "
            f"{cx:.1f},{cy + r * 0.86:.1f} "
            f"{cx - r * 0.75:.1f},{cy + r * 0.43:.1f} "
            f"{cx - r * 0.75:.1f},{cy - r * 0.43:.1f}"
        )
        poly_parts.append(f'<polygon points="{pts}" fill="{KEYWI_PALETTE[nib]}"/>')
    lines.append("".join(poly_parts))
    lines.append(
        f'<text id="keywi-title" x="20" y="{height - 28}" '
        f'font-family="ui-monospace,Consolas,monospace" font-size="11" '
        f'font-weight="700" fill="#0F172A">{title_text}</text>'
    )
    lines.append(
        f'<text id="keywi-subtitle" x="20" y="{height - 12}" '
        f'font-family="ui-monospace,Consolas,monospace" font-size="8.5" '
        f'fill="#475569">{subtitle_text}</text>'
    )
    lines.append("</svg>")
    return "\n".join(lines) + "\n"


def _strip_ns(tag: str) -> str:
    if "}" in tag:
        return tag.split("}", 1)[1]
    return tag


def verify_keywi_mastery_stamp(
    svg_text: str,
    expected_receipt: Mapping[str, Any] | None = None,
    *,
    embargoed_repos: AbstractSet[str] = DEFAULT_EMBARGOED_REPOS,
) -> dict[str, Any]:
    """Fail-closed parser & integrity verifier for ProofDojo KeyWi SVG mastery stamps."""
    errors: list[str] = []
    if not isinstance(svg_text, str) or not svg_text.strip():
        return {"valid": False, "errors": ["Empty or non-string SVG input"]}

    if "<!DOCTYPE" in svg_text.upper() or "<!ENTITY" in svg_text.upper():
        return {"valid": False, "errors": ["Forbidden XML DOCTYPE/ENTITY declaration"]}

    # Allow ONLY the exact SVG XML namespace literal; forbid all other http(s)/external URLs.
    scrubbed = svg_text.replace(f'xmlns="{SVG_XMLNS}"', "", 1)
    if _EXTERNAL_URL_RE.search(scrubbed):
        return {"valid": False, "errors": ["Forbidden external URL or active script/href reference in SVG"]}

    try:
        root = ET.fromstring(svg_text)
    except ET.ParseError as exc:
        return {"valid": False, "errors": [f"Malformed SVG XML: {exc}"]}

    if root.tag != f"{{{SVG_XMLNS}}}svg":
        return {"valid": False, "errors": [f"Invalid SVG root element: {root.tag!r}"]}

    for elem in root.iter():
        local_name = _strip_ns(elem.tag).lower()
        if local_name in _FORBIDDEN_SVG_TAGS:
            errors.append(f"Forbidden SVG tag <{local_name}>")
        for attr_name, attr_val in elem.attrib.items():
            if attr_name.lower().startswith("on"):
                errors.append(f"Forbidden SVG event handler attribute {attr_name!r}")
            if _EXTERNAL_URL_RE.search(attr_val):
                errors.append(f"Forbidden external URL in attribute {attr_name!r}")
    if errors:
        return {"valid": False, "errors": errors}

    hex_str = root.attrib.get("data-keywi-hex")
    if not isinstance(hex_str, str) or not _LOWER_HEX_EVEN_RE.match(hex_str):
        return {"valid": False, "errors": ["Missing or malformed data-keywi-hex attribute"]}

    raw = bytes.fromhex(hex_str)
    if len(raw) < 72:
        return {"valid": False, "errors": [f"KeyWi payload too short: {len(raw)} < 72 bytes"]}

    if raw[0:2] != KEYWI_MAGIC:
        return {"valid": False, "errors": [f"Invalid KeyWi magic bytes: {raw[0:2]!r}"]}

    version = raw[2]
    if version != KEYWI_VERSION:
        return {"valid": False, "errors": [f"Unsupported KeyWi version: {version}"]}

    pass_count, slug_len = struct.unpack(">HH", raw[3:7])
    if pass_count < 1:
        return {"valid": False, "errors": ["Invalid pass_count < 1 in payload"]}
    if not (1 <= slug_len <= 128):
        return {"valid": False, "errors": [f"Invalid lab_slug_len {slug_len} in payload"]}

    expected_len = 7 + slug_len + 32 + 32
    if len(raw) != expected_len:
        return {
            "valid": False,
            "errors": [f"KeyWi payload length mismatch: actual={len(raw)} expected={expected_len}"],
        }

    try:
        lab_slug = raw[7 : 7 + slug_len].decode("ascii")
    except UnicodeDecodeError:
        return {"valid": False, "errors": ["Non-ASCII lab_slug in KeyWi payload"]}

    if not _SAFE_SLUG_RE.match(lab_slug):
        return {"valid": False, "errors": [f"Unsafe lab_slug in KeyWi payload: {lab_slug!r}"]}

    embargoed_lower = {str(r).strip().lower() for r in embargoed_repos if str(r).strip()}
    slug_low = lab_slug.lower()
    for emb in sorted(embargoed_lower):
        if slug_low == emb or emb in slug_low:
            return {"valid": False, "errors": [f"Wall-W4 embargoed lab_slug rejected: {lab_slug!r}"]}

    leaf_hash = raw[7 + slug_len : 39 + slug_len]
    integrity_tag = raw[39 + slug_len : 71 + slug_len]
    leaf_hex = leaf_hash.hex()

    expected_tag = hashlib.sha256(KEYWI_INTEGRITY_TAG + raw[: 39 + slug_len]).digest()
    if not hmac.compare_digest(integrity_tag, expected_tag):
        return {"valid": False, "errors": ["KeyWi integrity tag mismatch (tampered data-keywi-hex)"]}

    # Cross-check bound SVG attributes against decoded binary payload
    if root.attrib.get("data-keywi-version") != str(KEYWI_VERSION):
        errors.append("data-keywi-version mismatch")
    if root.attrib.get("data-keywi-label") != lab_slug:
        errors.append("data-keywi-label mismatch with data-keywi-hex")
    if root.attrib.get("data-keywi-passes") != str(pass_count):
        errors.append("data-keywi-passes mismatch with data-keywi-hex")
    if root.attrib.get("data-keywi-leaf") != leaf_hex:
        errors.append("data-keywi-leaf mismatch with data-keywi-hex")

    # Cross-check canonical <metadata> JSON
    meta_elem = root.find(f"{{{SVG_XMLNS}}}metadata")
    if meta_elem is None or not meta_elem.text:
        errors.append("Missing <metadata> element in KeyWi SVG")
    else:
        try:
            meta = json.loads(meta_elem.text)
        except json.JSONDecodeError as exc:
            errors.append(f"Malformed <metadata> JSON: {exc}")
        else:
            if not isinstance(meta, dict):
                errors.append("<metadata> must be a JSON object")
            else:
                if meta.get("schema") != MASTERY_PCAB_SCHEMA:
                    errors.append("Invalid <metadata> schema")
                if meta.get("split") not in ALLOWED_SPLITS:
                    errors.append(f"Invalid <metadata> split: {meta.get('split')!r}")
                if meta.get("open_record_safe") is not True:
                    errors.append("<metadata> open_record_safe is not True")
                if meta.get("lab_slug") != lab_slug:
                    errors.append("<metadata> lab_slug mismatch with data-keywi-hex")
                if meta.get("pass_count") != pass_count:
                    errors.append("<metadata> pass_count mismatch with data-keywi-hex")
                if meta.get("leaf_hash") != leaf_hex:
                    errors.append("<metadata> leaf_hash mismatch with data-keywi-hex")

    # Cross-check A2 hexagonal lattice <polygon> nibble colors
    polygons = root.findall(f"{{{SVG_XMLNS}}}polygon")
    expected_nibbles: list[int] = []
    for b in raw:
        expected_nibbles.append((b >> 4) & 0x0F)
        expected_nibbles.append(b & 0x0F)
    if len(polygons) != len(expected_nibbles):
        errors.append(
            f"A2 lattice polygon count mismatch: got {len(polygons)}, expected {len(expected_nibbles)}"
        )
    else:
        for idx, (poly, nib) in enumerate(zip(polygons, expected_nibbles, strict=True)):
            if poly.attrib.get("fill") != KEYWI_PALETTE[nib]:
                errors.append(f"A2 lattice polygon[{idx}] color tampered")
                break

    # Cross-check visible <text> elements
    expected_title, expected_subtitle = _expected_svg_texts(lab_slug, pass_count, leaf_hex, len(raw))
    texts = {
        el.attrib.get("id", f"idx_{i}"): (el.text or "")
        for i, el in enumerate(root.findall(f"{{{SVG_XMLNS}}}text"))
    }
    if texts.get("keywi-title") != expected_title:
        errors.append("Visible SVG title text mismatch with KeyWi payload")
    if texts.get("keywi-subtitle") != expected_subtitle:
        errors.append("Visible SVG subtitle text mismatch with KeyWi payload")

    # Optional bit-exact receipt verification
    receipt_matched = False
    if expected_receipt is not None:
        try:
            exp_pcab = build_mastery_pcab(expected_receipt, embargoed_repos=embargoed_repos)
            exp_leaf = ctl_leaf_hash(exp_pcab)
        except (TypeError, ValueError) as exc:
            errors.append(f"Invalid expected_receipt: {exc}")
        else:
            if not hmac.compare_digest(leaf_hash, exp_leaf):
                errors.append("ctl_leaf_hash mismatch against expected_receipt")
            if lab_slug != exp_pcab["lab_slug"]:
                errors.append("lab_slug mismatch against expected_receipt")
            if pass_count != int(exp_pcab["pass_count"]):
                errors.append("pass_count mismatch against expected_receipt")
            if not errors:
                receipt_matched = True

    return {
        "valid": len(errors) == 0,
        "version": version,
        "lab_slug": lab_slug,
        "pass_count": pass_count,
        "leaf_hash": leaf_hex,
        "integrity_tag": integrity_tag.hex(),
        "payload_bytes": len(raw),
        "receipt_matched": receipt_matched,
        "errors": errors,
    }
