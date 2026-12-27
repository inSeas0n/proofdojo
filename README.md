<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="ProofDojo: Machine-Verified 6-Pillar Trust and Mastery Engine" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [`bpfcert-frontier`](https://doi.org/10.5281/zenodo.25316889) · [`ratchetcert-frontier`](https://doi.org/10.5281/zenodo.25647603) · [`systems`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# ProofDojo (`v0.1.0`)

**Machine-Verified 6-Pillar Trust & Mastery Engine (`OS · Learning · Teaching · Cryptography · Decentralized Technologies · Open Source`)**

ProofDojo combines a Pure-`Init` Lean `4.37.0` + Z3 `5.5.0` formally verified **Pedagogy, Zone-of-Proximal-Development (ZPD) & FSRS-Retention Mastery Kernel** with executable real-world `BugInjection` labs covering three zero-overlap frontier security domains:

1. **OS Pillar (`ProofDojo.Labs.OsLandlockLab`):** Linux **Landlock LSM** hierarchical capability monotonicity (`restrictSelf`, arbitrary `foldl` chains, cross-mount `rename` confinement, unknown-ABI fail-closed sanitization).
2. **Cryptography × Decentralized Pillar (`ProofDojo.Labs.CryptoFrostLab`):** **RFC 9591 FROST** threshold Schnorr signatures (`t`-of-`n` quorum validity, distinct signers, message+commitment binding factor, single-use nonce zeroization, identifiable abort).
3. **Decentralized × Cryptography Pillar (`ProofDojo.Labs.DecentMlsTreeKemLab`):** **RFC 9420 MLS TreeKEM** asynchronous group messaging (left-balanced `2n - 1` ratchet-tree bounds, parent-hash integrity, Forward Secrecy key erasure, Post-Compromise Security leaf entropy, single-commit epoch monotonicity).

## Architecture & Verification Guarantees

- **Pure-`Init` Lean `4.37.0`:** `0` Mathlib, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 native_decide`, axiom ceiling strictly `<= {propext}` (vendoring `ConstellationCoreSingle.lean v2.4.0`, excluded from Tier-1).
- **Z3 `5.5.0` 12-Law Pre-Lock (`PD01–PD12`):** `12/12` `PROVED_UNSAT` with `SAT` anti-vacuity and `100%` strict guard necessity (`0` `Implies`).
- **`C3/A` Diffo Golden Parity:** `48` deterministic `ConstellationCore.WireJson.Golden` vectors emitted by Lean `4.37.0` and matched at `r = 1.0` (`0` mismatches) by `src/proofdojo/engine.py`, paired with a hard-negative tampered-mutant test (`FAIL_PARITY_MISMATCH`).
- **Constructive `BugInjection` & Negative Controls:** `3` zero-axiom `ConstellationCore.BugCert` disproofs + non-vacuity separations (`H1` Landlock escalation, `H2` FROST nonce-reuse/missing-binding forgery, `H3` MLS skipped parent-hash/FS breach) and `4/4` failing kernel negative controls (`lean/neg/neg_01..04_*.lean`).
- **Anti-Goodhart Dual-TCB:** Ex-vendor Tier-1 `ProofDojo/Spec/SecuritySpec.lean` strictly `<= 5.0%` of project-owned LOC.

## Quickstart (`0 B` GPU)

```powershell
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'
uv run --no-project --with z3-solver python scripts/verify_proofdojo_z3_laws.py
Push-Location lean
lake build
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
Pop-Location
$env:PYTHONPATH = 'src'
python -m proofdojo.cli curriculum --mastered 1 --retention-bps 9000
python -m proofdojo.cli lab os-landlock --demo-exploit
python -m proofdojo.cli lab crypto-frost --demo-exploit
python -m proofdojo.cli lab decent-mls --demo-exploit
python -m proofdojo.cli verify-parity
uv run --no-project --with pytest pytest tests/ -v
python scripts/trust_audit.py --self-test --root .
```

## Phase 2 (Upstream Rust/C11 Crate Binding & `5/5` Palomar Seal)

See [docs/PHASE2_UPSTREAM_DIFFO_PALOMAR_BRIEF.md](docs/PHASE2_UPSTREAM_DIFFO_PALOMAR_BRIEF.md) for the clean `<60k` `/goal` launch brief binding live pinned `ZcashFoundation/frost`, `openmls/openmls`, and Linux `security/landlock` (C11 ASan+UBSan) with `5/5` Palomar `KERNEL_PARANOID` and `PASS_PREPUBLISH_READY`.

## Attribution, License & Disclosure

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; `company: null`; ORCID: `0009-0007-1081-324X`; `https://jordanendres.com`; GitHub `@inSeas0n`; HuggingFace `@jdendres93`).
- **AI Assistance Disclosure:** Architecture, proofs, and verification gates were directed and reviewed by Jordan D. Endres with AI assistance from Gemini 4 Neon (XHigh); all Z3 laws, Lean 4.37.0 theorems, negative controls, and Diffo parity checks are independently machine-verified.
- **License:** MIT (`LICENSE`).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Linux Landlock, Zcash Foundation FROST, OpenMLS, Gemini, or Google products denote third-party tools or standards evaluated, and all trademarks belong to their respective owners.
