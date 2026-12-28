# ProofDojo Agent Instructions

- **Scope:** Standalone 6-pillar machine-verified Teaching & Learning engine (`OS · Learning · Teaching · Cryptography · Decentralized · Open Source`) with 8 interactive Socratic BugInjection labs (Labs 1–5 + VeriEpoch Labs 7–9).
- **Toolchain:** Pure-`Init` Lean `4.37.0` (`lean/lean-toolchain`, `0` Mathlib, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `<= {propext}`), Python `>= 3.11` stdlib, Z3.
- **Hardware & Git Walls:** Strictly `0 B` GPU (`CUDA_VISIBLE_DEVICES='-1'`, `ELAN_NO_UPDATE='1'`, `PYTHONUTF8='1'`, `HIPPO_TELEMETRY='0'`, `CONNECTOME_DISABLE_LEDGER='1'`, Ollama `size_vram == 0`), `100%` LF line endings, local commits only (`0` autonomous `git push` or external mints).
- **Anti-Goodhart Dual-TCB & Kernel #6:** Keep `lean/Vendor/ConstellationCoreSingle.lean` (`v2.4.0`, pinned in `artifacts/constellation_core_pin.json`) excluded from Tier-1, keep all statement-referenced defs in `Spec/{SecuritySpec,HoistedSpec}.lean` (`<= 5.0%` ex-vendor, `0` smuggled defs, `0` `BugInjection` imports in `Spec/`).
- **Verify Before Commit:** `verify_proofdojo_z3_laws.py`, `lake build` (`Challenge.lean`), `VerifyAxioms.lean`, `EmitGoldenVectors.lean`, `pytest tests/ -v`, `ruff check`, `scripts/trust_audit.py --self-test --root .`, Kernel #6 `#trusted_closure`, and `agy-verify publish-audit --paranoid --palomar-ready --check-git-hygiene`.
