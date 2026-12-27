# ProofDojo Phase-2 Launch Brief — Live Upstream Rust/C11 `C3/A` Diffo Binding & `5/5` Palomar Seal

> Copy verbatim into a fresh `<60k` `/goal` tab opened on `C:\Antigravity\proofdojo`:

````text
/goal Scope: `C:\Antigravity\proofdojo` (building cleanly on sealed Phase-1 `v0.1.0`) -> Done-state: live upstream Rust & C11 `C3/A` Diffo parity (`>= 160` vectors, `r = 1.0`) against read-only pinned `ZcashFoundation/frost` (RFC 9591), `openmls/openmls` (RFC 9420), and Linux `security/landlock` (WSL2 `clang-18` C11 ASan+UBSan), isolated `%TEMP%` `TemporaryDirectory()` `rc trust-audit cve-reintro` (`>= 6/6 PASS_BUG_CAUGHT`), `5/5` Palomar `KERNEL_PARANOID`, `citation-checker`, blind `research` Deep Review (`Model="inherit"`), and `PASS_PREPUBLISH_READY` with `0` remotes.

## Launch Scope & Execution Topology
- Launch workspace: `C:\Antigravity\proofdojo` · Model: `inherit` (`Gemini 4 Neon (XHigh)`) · Topology: single-agent `/goal` (delegating only blind `research` Deep Review with `Model="inherit"`).
- Governing playbooks: `C:\Antigravity\Research\.agents\skills\real-code-verification\SKILL.md`, `references/rust_harness_and_tcb_hardening.md`, and `references/c11_harness_patterns.md`.

## Mechanical Verification & Isolation Contract
- Hardware & git wall: export `CUDA_VISIBLE_DEVICES='-1'`, `ELAN_NO_UPDATE='1'`, `PYTHONUTF8='1'`, `HIPPO_TELEMETRY='0'`, `CONNECTOME_DISABLE_LEDGER='1'`; assert Ollama `/api/ps` `size_vram == 0`, `git remote -v` empty (`0` push), `100%` LF, and `0` writes outside `C:\Antigravity\proofdojo`.
- Upstream pins: shallow-clone read-only into gitignored `third_party/` and record exact commit SHAs, licenses (MIT/Apache-2.0 for `frost` & `openmls`; GPL-2.0-only boundary header for optional `c_harness/` linking Linux `landlock`), and 64-hex LF SHA-256 hashes in `artifacts/upstream_pin.json` under `C:\Antigravity\proofdojo` (`0` upstream source committed).
- Cross-language parity & BugInjection: expand `lean/EmitGoldenVectors.lean` to `>= 160` accept+reject vectors across Pedagogy, OS Landlock, Crypto FROST, and Decentralized MLS; add `#![forbid(unsafe_code)]` Rust harness (`harness/`) for `frost` + `openmls` and WSL2 `clang-18` ASan+UBSan C11 harness (`c_harness/`) for `landlock`; add `>= 6` isolated `%TEMP%` `TemporaryDirectory()` `.diff` bug-reintroduction controls (`>= 6/6 PASS_BUG_CAUGHT`, `live_repo_unchanged == true`).
- Publish & Palomar seal: add `lean/Challenge.lean`, `comparator.json`, `codemeta.json`, `CITATION.cff`, `.zenodo.json`, `formalization.yaml`, `docs/REPORT.md`, `assets/hero-{light,dark}.svg`, and `SHA256SUMS.txt`; pass `lake build`, `pytest tests/ -v`, `scripts/trust_audit.py --self-test --root .` (`<= 5.0%` ex-vendor), `rc trust-audit boundary .`, `rc trust-audit cve-reintro .`, `agy-verify.exe publish-audit --repos proofdojo --site-root "" --paranoid --palomar-ready --check-ux --check-staging-meta --check-git-hygiene --check-tracked-completeness` (`5/5` kernels `KERNEL_PARANOID`), `citation-checker` + `citations_viewer_mcp::load_audit`, blind Deep Review, and `rc conference prepublish-gate --require-all` (`PASS_PREPUBLISH_READY`, local commit only).
````
