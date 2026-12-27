# ProofDojo Agent Instructions

- **Scope:** Standalone 6-pillar machine-verified Teaching & Learning engine (`OS · Learning · Teaching · Cryptography · Decentralized · Open Source`).
- **Toolchain:** Pure-`Init` Lean `4.37.0` (`lean/lean-toolchain`, `0` Mathlib, `0 Classical.choice`, `0 sorryAx`, `<= {propext}`), Python `>= 3.11` stdlib, Z3 `5.5.0`.
- **Hardware & Git Walls:** Strictly `0 B` GPU (`CUDA_VISIBLE_DEVICES='-1'`, `ELAN_NO_UPDATE='1'`, `PYTHONUTF8='1'`, `HIPPO_TELEMETRY='0'`, `CONNECTOME_DISABLE_LEDGER='1'`, Ollama `size_vram == 0`), `100%` LF line endings, local commits only (`0` autonomous `git push` or external mints).
- **Anti-Goodhart Dual-TCB:** Keep `lean/Vendor/ConstellationCoreSingle.lean` (`v2.4.0`) excluded from Tier-1 (`lean/ProofDojo/Spec/SecuritySpec.lean <= 5.0%` ex-vendor).
- **Verify Before Commit:** `verify_proofdojo_z3_laws.py`, `lake build`, `VerifyAxioms.lean`, `EmitGoldenVectors.lean`, `pytest tests/ -v`, `scripts/trust_audit.py --self-test --root .`, and `ruff check src scripts tests`.
