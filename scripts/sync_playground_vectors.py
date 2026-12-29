"""Deterministic 184-Vector Sync & Zero-CDN Hygiene Gate for `assets/proofdojo_interactive_lab.html`.

Embeds all 120 Lean-emitted vectors from `artifacts/golden_vectors.json` plus all 64
Lean-emitted vectors from `artifacts/gar_fy_golden_vectors.json` (184 total) into the
standalone zero-CDN HTML playground (`<script id="proofdojoGoldenVectors" type="application/json">`)
with 100% LF endings, strict CSP verification, and zero external URL / host-path leaks.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_HTML = ROOT / "assets" / "proofdojo_interactive_lab.html"
CORE_GOLDEN = ROOT / "artifacts" / "golden_vectors.json"
GAR_FY_GOLDEN = ROOT / "artifacts" / "gar_fy_golden_vectors.json"

DATA_TAG_RE = re.compile(
    r'(<script id="proofdojoGoldenVectors" type="application/json">)(.*?)(</script>)',
    re.DOTALL,
)

FORBIDDEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("external_http_url", re.compile(r"https?://", re.IGNORECASE)),
    ("external_link_tag", re.compile(r"<link\b", re.IGNORECASE)),
    ("external_script_src", re.compile(r"<script\b[^>]*\bsrc\s*=", re.IGNORECASE)),
    ("windows_user_path", re.compile(r"[A-Za-z]:\\Users\\|/Users/", re.IGNORECASE)),
    ("antigravity_host_path", re.compile(r"[A-Za-z]:\\Antigravity\\", re.IGNORECASE)),
)


def load_combined_vectors(repo_root: Path = ROOT) -> dict[str, Any]:
    core_rows = json.loads((repo_root / "artifacts" / "golden_vectors.json").read_text(encoding="utf-8"))
    gar_rows = json.loads(
        (repo_root / "artifacts" / "gar_fy_golden_vectors.json").read_text(encoding="utf-8")
    )
    return {
        "schema": "proofdojo.playground_golden_vectors.v4",
        "core_count": len(core_rows),
        "gar_fy_count": len(gar_rows),
        "total_count": len(core_rows) + len(gar_rows),
        "core_vectors": core_rows,
        "gar_fy_vectors": gar_rows,
    }


def scan_html_hygiene(html_text: str) -> list[str]:
    violations: list[str] = []
    if "\r" in html_text:
        violations.append("cr_byte_present")
    if "default-src 'none'" not in html_text:
        violations.append("missing_strict_csp")
    for name, pat in FORBIDDEN_PATTERNS:
        if pat.search(html_text):
            violations.append(name)
    return violations


def sync_playground_html(repo_root: Path = ROOT, html_path: Path | None = None) -> dict[str, Any]:
    target = html_path or (repo_root / "assets" / "proofdojo_interactive_lab.html")
    raw_html = target.read_text(encoding="utf-8").replace("\r\n", "\n")
    payload = load_combined_vectors(repo_root)
    serialized = json.dumps(payload, separators=(",", ":"), ensure_ascii=True).replace("</", "<\\/")

    if not DATA_TAG_RE.search(raw_html):
        raise RuntimeError(f"Missing <script id='proofdojoGoldenVectors'> slot in {target}")
    updated = DATA_TAG_RE.sub(lambda m: f"{m.group(1)}{serialized}{m.group(3)}", raw_html, count=1)

    violations = scan_html_hygiene(updated)
    if violations:
        raise RuntimeError(f"HTML hygiene violation(s): {violations}")

    target.write_text(updated, encoding="utf-8", newline="\n")
    digest = hashlib.sha256(target.read_bytes()).hexdigest()
    rel_label = (
        target.relative_to(repo_root).as_posix()
        if target.is_relative_to(repo_root)
        else target.name
    )
    return {
        "html_path": rel_label,
        "html_bytes": target.stat().st_size,
        "html_sha256": digest,
        "core_vectors": payload["core_count"],
        "gar_fy_vectors": payload["gar_fy_count"],
        "total_vectors": payload["total_count"],
        "hygiene_violations": violations,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Embed 184 Lean golden vectors into ProofDojo HTML playground.")
    parser.add_argument("--root", default=str(ROOT), help="Repository root path.")
    ns = parser.parse_args(argv)
    rep = sync_playground_html(Path(ns.root).resolve())
    print(json.dumps(rep, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
