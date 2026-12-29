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

# ProofDojo (`v0.4.0`)

**Machine-Verified 6-Pillar Trust & Mastery Engine (`OS · Learning · Teaching · Cryptography · Decentralized Technologies · Open Source`)**

ProofDojo converges a Pure-`Init` Lean `4.37.0` + Z3 `5.4.1` + C11 formally verified **Pedagogy, ZPD & FSRS-Retention Mastery Kernel** with **10** unified real-world `BugInjection` Socratic mastery labs across all 6 Core Mission Pillars and a standalone zero-CDN 10-lab interactive playground (`assets/proofdojo_interactive_lab.html`):

1. **OS — Lab 1 (`OsLandlockLab`):** Linux **Landlock LSM** hierarchical capability monotonicity (`restrictSelf`, arbitrary `foldl` chains, cross-mount `rename`, unknown-ABI sanitization; `H1`).
2. **Crypto × Decentralized — Lab 2 (`CryptoFrostLab`):** **RFC 9591 FROST** threshold Schnorr signatures (`t`-of-`n` quorum, distinct signers, commitment binding, single-use nonce zeroization, identifiable abort; `H2`).
3. **Decentralized × Crypto — Lab 3 (`DecentMlsTreeKemLab`):** **RFC 9420 MLS TreeKEM** asynchronous group commits (`2n - 1` tree bounds, parent-hash integrity, FS erasure, PCS entropy, epoch monotonicity; `H3`).
4. **OS × Open Source — Lab 4 (`OsEbpfAlu32Lab`):** Linux **eBPF Verifier ALU32** bounds refinement vs signed/unsigned wraparound & CVE-class sign-extension confusion disproof (`H4`).
5. **Decentralized × Crypto — Lab 5 (`DecentBftQuorumLab`):** **BFT `n >= 3f + 1` Quorum Intersection** (`q1 + q2 > n + f` honest overlap, plus minimal & parametric `q = 2f` split-brain disproofs; `H5`).
6. **Learning × Teaching × OSS — Lab 6 (`GarReflectedFyProofs` + `c_gar_fy/gar_fy_engine.c`):** **GAR** (`arXiv:2510.11769`) kernel-only mastery credit & zero-sum band conservation + **Reflected Fenchel-Young** (`arXiv:2612.30058`) 3-gap identity & split-conformal finite-sample coverage (`M01–M04`, 3-way Lean/C11/Python parity).
7. **OS — Lab 7 (`OsRealmWasiLab`, VeriEpoch):** **Confidential Realm Attestation** (RIM/REM, debug-off, 0 host aliases) + **WASI 16-bit transitive capability attenuation** (`H6`).
8. **Crypto × Decentralized — Lab 8 (`DecentC2spPeerDasLab`, VeriEpoch):** **C2SP anti-split-view witness quorum**, RFC 6962 `0x00`/`0x01` separation, and **EIP-7594 PeerDAS** exact integer sampling (`H7`).
9. **Learning × Teaching — Lab 9 (`LearningRlvrZpdLab`, VeriEpoch):** **Anytime-Valid `e`-Process RLVR** Ville stopping + unkilled-mutant `e = 0` veto + **Q-Matrix Rasch ZPD** diagnostic blame (`H8`).
10. **All 6 Core Mission Pillars × Kernel #6 — Lab 10 (`VeriWorldControlLab`, `ConstellationCore v4.0.0`):** Unified **VeriWorldControl** six-pillar synthesis (OS rewrite-resistant cap attenuation & rollback, Crypto PQ-PCS chunked ML-KEM healing, Decentralized PQC C2SP TLog quorum, Learning CLS-RSI wake/sleep MDL, Teaching world-model zero-leak ZPD, Open Source `C3/A` provenance) + Kernel #6 `TrustedClosure` proof-body invariance (`H9`).

## Architecture & Verification Guarantees

- **Pure-`Init` Lean `4.37.0` & Palomar `7/7` Seal:** `154` audited public theorems (`82` zero-axiom `[]`, `72` `[propext]`; `0` Mathlib, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 native_decide`), mirrored in `lean/Challenge.lean` and `comparator.json`, passing **5/5 `KERNEL_PARANOID`** (`lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`), **Kernel #6 `#trusted_closure`** (`PASS_TRUSTED_CLOSURE`, `0` smuggled defs), and **Kernel #7 `QED_LEAF`** (`PASS_KERNEL7_QED_LEAF`, `0` violations). Consumes verbatim vendored `ConstellationCoreSingle.lean v4.0.0` (`1,601,137 B`, pinned in `artifacts/constellation_core_pin.json`, excluded from Tier-1).
- **Z3 `19`-Law Pre-Lock (`PD01–PD19`):** `19/19` `PROVED_UNSAT` with `SAT` anti-vacuity and `75/75` (`100%`) strict guard necessity (`0` `Implies`).
- **`C3/A` Diffo Golden Parity & Isolated TempDir Mutants:** `184` deterministic Lean-emitted vectors (`120` in `artifacts/golden_vectors.json` + `64` in `artifacts/gar_fy_golden_vectors.json`) matched at `r = 1.0` (`0` mismatches) across Python & C11, paired with tampered-mutant fail-closed controls (`FAIL_PARITY_MISMATCH`) and `13/13` isolated `TemporaryDirectory()` mutants (`9` engine + `4` C11; `PASS_BUG_CAUGHT`, `live_repo_unchanged == true`).
- **Constructive `BugInjection`, Non-Vacuity & Negative Controls:** `9` zero-axiom `BugCert` disproof suites (`H1–H9`) + `4` GAR/FY mutant disproofs (`M01–M04`), `12` concrete `NonVacuity` inhabitants across Pedagogy + all 10 labs, and `14/14` failing kernel negative controls (`lean/neg/neg_*.lean`).
- **Standalone Zero-CDN 10-Lab Playground (`assets/proofdojo_interactive_lab.html`):** Light/dark interactive Socratic lab explorer covering all 10 labs (`0` external scripts/stylesheets/URLs, Chrome CDP verified across `1440x900`, `768x1024`, `390x844` × light/dark with `0 px` overflow and `0` console errors).
- **Anti-Goodhart Dual-TCB:** Ex-vendor Tier-1 (all `Spec/*.lean`: `SecuritySpec` 45 + `HoistedSpec` 123 + `GarReflectedFySpec` 203 = `371` LOC) strictly `<= 5.0%` of project-owned LOC (`4.58%`, `371 / 8,100` LOC; `0.97%` inclusive of `30,243` LOC vendored canon).

## Quickstart (`0 B` GPU)

```powershell
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'
python scripts/verify_proofdojo_z3_laws.py
Push-Location lean
lake build
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGarFyGoldenVectors.lean
Pop-Location
$env:PYTHONPATH = 'src'
python -m proofdojo.cli curriculum --mastered 1,2,3,4,5,6,7,8,9,10 --retention-bps 9000
python -m proofdojo.cli lab veriworld-control --demo-exploit
python -m proofdojo.cli verify-parity
pytest tests/ -v -p no:cacheprovider
python scripts/trust_audit.py --self-test --root .
```

## Phase 2 (Upstream Rust/C11 Crate Binding & `5/5` Palomar Seal)

See [docs/PHASE2_UPSTREAM_DIFFO_PALOMAR_BRIEF.md](docs/PHASE2_UPSTREAM_DIFFO_PALOMAR_BRIEF.md) for the clean `<60k` `/goal` launch brief binding live pinned `ZcashFoundation/frost`, `openmls/openmls`, and Linux `security/landlock` (C11 ASan+UBSan) with `5/5` Palomar `KERNEL_PARANOID` and `PASS_PREPUBLISH_READY`.

## Attribution, License & Disclosure

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; `company: null`; ORCID: `0009-0007-1081-324X`; `https://jordanendres.com`; GitHub `@inSeas0n`; HuggingFace `@jdendres93`).
- **AI Assistance Disclosure:** Architecture, proofs, and verification gates were directed and reviewed by Jordan D. Endres with AI assistance from Gemini 4 Neon (XHigh); all Z3 laws, Lean 4.37.0 theorems, negative controls, and Diffo parity checks are independently machine-verified.
- **License:** MIT (`LICENSE`).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Linux Landlock, Zcash Foundation FROST, OpenMLS, Gemini, or Google products denote third-party tools or standards evaluated, and all trademarks belong to their respective owners.
