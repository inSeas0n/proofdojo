"""Zero-CDN Hygiene, 184-Vector Embedded Parity & Headless Chrome CDP 6/6 QA Tests."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import os
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
HTML_PATH = ROOT / "assets" / "proofdojo_interactive_lab.html"
SYNC_SCRIPT = ROOT / "scripts" / "sync_playground_vectors.py"
CDP_SCRIPT = ROOT / "scripts" / "qa_playground_cdp.mjs"
CORE_GOLDEN = ROOT / "artifacts" / "golden_vectors.json"
GAR_FY_GOLDEN = ROOT / "artifacts" / "gar_fy_golden_vectors.json"


def _load_sync_module():
    spec = importlib.util.spec_from_file_location("sync_playground_vectors", SYNC_SCRIPT)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _cpu_env() -> dict[str, str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"
    env["NO_PROXY"] = "127.0.0.1,localhost"
    env["no_proxy"] = "127.0.0.1,localhost"
    return env


def test_playground_zero_cdn_strict_csp_and_lf_hygiene() -> None:
    assert HTML_PATH.is_file(), f"Missing standalone playground: {HTML_PATH}"
    raw_bytes = HTML_PATH.read_bytes()
    assert b"\r" not in raw_bytes, "CR byte detected in assets/proofdojo_interactive_lab.html"
    html_text = raw_bytes.decode("utf-8")

    sync_mod = _load_sync_module()
    assert sync_mod.scan_html_hygiene(html_text) == []
    assert "default-src 'none'" in html_text
    assert "http://" not in html_text.lower()
    assert "https://" not in html_text.lower()
    assert not re.search(r"<link\b", html_text, re.IGNORECASE)
    assert not re.search(r"<script\b[^>]*\bsrc\s*=", html_text, re.IGNORECASE)


def test_playground_embedded_184_golden_vectors_match_lean_artifacts() -> None:
    html_text = HTML_PATH.read_text(encoding="utf-8")
    m = re.search(
        r'<script id="proofdojoGoldenVectors" type="application/json">(.*?)</script>',
        html_text,
        re.DOTALL,
    )
    assert m is not None, "Missing embedded proofdojoGoldenVectors JSON script tag"
    embedded = json.loads(m.group(1).replace("<\\/", "</"))
    core_src = json.loads(CORE_GOLDEN.read_text(encoding="utf-8"))
    gar_src = json.loads(GAR_FY_GOLDEN.read_text(encoding="utf-8"))

    assert embedded["schema"] == "proofdojo.playground_golden_vectors.v4"
    assert embedded["core_count"] == 120
    assert embedded["gar_fy_count"] == 64
    assert embedded["total_count"] == 184
    assert embedded["core_vectors"] == core_src
    assert embedded["gar_fy_vectors"] == gar_src


def test_playground_chrome_cdp_6_of_6_viewports_and_184_js_parity() -> None:
    proc = subprocess.run(
        ["node", str(CDP_SCRIPT)],
        cwd=str(ROOT),
        env=_cpu_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"Chrome CDP QA failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    report = json.loads(proc.stdout)

    assert report["ok"] is True
    assert report["html_sha256"] == hashlib.sha256(HTML_PATH.read_bytes()).hexdigest()
    assert report["viewports_passed"] == 6
    assert report["viewports_total"] == 6
    assert report["max_overflow_px"] == 0
    assert report["console_errors"] == 0
    assert report["page_errors"] == 0
    assert report["external_requests"] == 0
    assert report["file_url_offline_ok"] is True

    expected_matrix = {
        ("light", "1440x900"),
        ("light", "768x1024"),
        ("light", "390x844"),
        ("dark", "1440x900"),
        ("dark", "768x1024"),
        ("dark", "390x844"),
    }
    observed = {(v["theme"], v["viewport"]) for v in report["viewports"] if v["pass"] and v["overflowPx"] == 0}
    assert observed == expected_matrix

    parity = report["parity"]
    assert parity["passed"] is True
    assert parity["total"] == 184
    assert parity["matched"] == 184
    assert parity["mismatches"] == 0
    assert parity["pearson_r"] == 1
    assert "GAR" in report["lab6_title"]
    assert "CertKernelMPC" in report["lab10_title"]


def test_sync_playground_vectors_idempotent_and_hygiene_rejects_hazards(tmp_path: Path) -> None:
    """Verify deterministic vector sync round-trip and hard-negative hygiene scanner rejection."""
    sync_mod = _load_sync_module()

    copy_html = tmp_path / "proofdojo_interactive_lab.html"
    orig_bytes = HTML_PATH.read_bytes()
    copy_html.write_bytes(orig_bytes)

    rep1 = sync_mod.sync_playground_html(ROOT, copy_html)
    rep2 = sync_mod.sync_playground_html(ROOT, copy_html)
    assert rep1["total_vectors"] == 184
    assert rep1["core_vectors"] == 120
    assert rep1["gar_fy_vectors"] == 64
    assert rep1["hygiene_violations"] == []
    assert rep1["html_sha256"] == rep2["html_sha256"] == hashlib.sha256(orig_bytes).hexdigest()

    # Hard-negative hygiene checks: every forbidden pattern MUST be caught
    base_clean = (
        "<!DOCTYPE html><html><head>"
        "<meta http-equiv=\"Content-Security-Policy\" content=\"default-src 'none'\">"
        "</head><body>ok</body></html>\n"
    )
    assert sync_mod.scan_html_hygiene(base_clean) == []
    assert "cr_byte_present" in sync_mod.scan_html_hygiene(base_clean + "\r\n")
    assert "missing_strict_csp" in sync_mod.scan_html_hygiene("<html><body>no csp</body></html>\n")
    assert "external_http_url" in sync_mod.scan_html_hygiene(
        base_clean.replace("ok", "https://cdn.example.invalid/x.js")
    )
    assert "external_link_tag" in sync_mod.scan_html_hygiene(
        base_clean.replace("ok", '<link rel="stylesheet" href="a.css">')
    )
    assert "external_script_src" in sync_mod.scan_html_hygiene(
        base_clean.replace("ok", '<script src="a.js"></script>')
    )
    assert "windows_user_path" in sync_mod.scan_html_hygiene(
        base_clean.replace("ok", "C:\\Users\\alice\\secret.txt")
    )
    assert "antigravity_host_path" in sync_mod.scan_html_hygiene(
        base_clean.replace("ok", "C:\\Antigravity\\proofdojo\\a.txt")
    )
