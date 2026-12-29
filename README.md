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

**Unified 10-Lab Machine-Verified 6-Pillar Trust & Mastery Engine (`OS · Learning · Teaching · Cryptography · Decentralized Technologies · Open Source`)**

ProofDojo `v0.4.0` unifies a Pure-`Init` Lean `4.37.0` + Z3 `5.4.1` + C11 formally verified **Pedagogy, Zone-of-Proximal-Development (ZPD) & FSRS-Retention Mastery Kernel** with **10** executable `BugInjection` Socratic mastery labs and a Chrome-CDP `6/6` QA'd standalone zero-CDN interactive playground (`assets/proofdojo_interactive_lab.html`):

1. **OS — Lab 1 (`OsLandlockLab`):** Linux **Landlock LSM** hierarchical capability monotonicity (`restrictSelf`, arbitrary `foldl` chains, cross-mount `rename`, unknown-ABI sanitization; `H1`).
2. **Crypto × Decentralized — Lab 2 (`CryptoFrostLab`):** **RFC 9591 FROST** threshold Schnorr signatures (`t`-of-`n` quorum, distinct signers, commitment binding, single-use nonce zeroization, identifiable abort; `H2`).
3. **Decentralized × Crypto — Lab 3 (`DecentMlsTreeKemLab`):** **RFC 9420 MLS TreeKEM** asynchronous group crypto (`2n - 1` ratchet-tree bounds, parent-hash integrity, Forward Secrecy, PCS entropy, single-commit epoch monotonicity; `H3`).
4. **OS × Open Source — Lab 4 (`OsEbpfAlu32Lab`):** Linux **eBPF Verifier ALU32** subregister bounds refinement vs CVE-class signed/unsigned wraparound confusion (`H4`).
5. **Decentralized × Crypto — Lab 5 (`DecentBftQuorumLab`):** **BFT `n >= 3f + 1` Quorum Intersection** (`q1 + q2 > n + f` honest overlap vs minimal and parametric `q = 2f` split-brain disproofs; `H5`).
6. **Learning × Teaching — Lab 6 (`GarReflectedFyProofs`):** **GAR** (`arXiv:2510.11769`) kernel-gated adversarial RL (zero credit on `sorry`, fusion monotonicity, zero-sum band conservation) + **Reflected Fenchel-Young Conformal Calibration** (`arXiv:2612.30058`: exact 3-gap `RatQ` identity, self-centering cure, finite-sample split-conformal coverage; `M01–M04`).
7. **OS — Lab 7 (`OsRealmWasiLab`):** **Confidential Realm Attestation** (`rimMatches`, `remChainValid`, `debugDisabled`, `hostAliasCount == 0`) + **WASI 16-bit transitive attenuation** (`H6`).
8. **Crypto × Decentralized — Lab 8 (`DecentC2spPeerDasLab`):** **C2SP anti-split-view witness quorum** (`n + f < 2t`), RFC 6962 `0x00`/`0x01` domain separation, and **EIP-7594 PeerDAS** exact integer sampling (`s >= 16`; `H7`).
9. **Learning × Teaching — Lab 9 (`LearningRlvrZpdLab`):** **Anytime-Valid `e`-Process RLVR** Ville optional-stopping immunity, unkilled-mutant `e = 0` veto, **Q-Matrix diagnostic blame** (`andNotBits 16`), and Rasch ZPD (`H8`).
10. **OS × Crypto × Decentralized — Lab 10 (`CertMpcCdtLab`, Wave 92 CertKernelMPC):** **seL4 CDT** non-amplifying mint & transitive subtree revocation (`0` dangling aliases) + Linux `memfd_seal` (`0xF`) immutability, **`F_{M_61}` SPDZ** Beaver-triple multiplication & global-MAC forgery detection (`(alpha * delta) % M61 != 0`), and **FormalEcon** (`arXiv:2612.23709`) VCG Clarke-Pivot DSIC & IR (`H9–H10`).

## Architecture & Verification Guarantees

- **Pure-`Init` Lean `4.37.0` & Palomar `7/7` Seal:** `175` audited public theorems (`88` zero-axiom `[]`, `87` `[propext]`; `0` Mathlib, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 native_decide`), `5/5 KERNEL_PARANOID` (`lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`), Kernel `#6` `#trusted_closure` (`PASS_TRUSTED_CLOSURE`, `0` smuggled defs), and Kernel `#7` `PASS_QED_LEAF` (`0` `.olean` execution leaks).
- **Z3 `20`-Law Pre-Lock (`PD01–PD20`):** `20/20` `PROVED_UNSAT` with `SAT` anti-vacuity and `74/74` (`100%`) strict guard necessity (`0` `Implies`).
- **4-Way Golden Parity & Isolated TempDir Mutants:** `184` Lean-emitted vectors (`120` core in `artifacts/golden_vectors.json` + `64` GAR/FY in `artifacts/gar_fy_golden_vectors.json`) matched at `r = 1.0` (`0` mismatches) across Lean, Python, C11, and Browser-JS, paired with `10/10` Python + `4/4` C11 isolated `TemporaryDirectory()` mutants (`PASS_BUG_CAUGHT`, `live_repo_unchanged == true`).
- **Constructive `BugInjection`, Non-Vacuity & Negative Controls:** `10` zero-axiom `BugCert` disproofs (`H1–H10`) + `4` GAR/FY disproofs (`M01–M04`), `12` core + `4` GAR/FY `NonVacuity` inhabitants, and `15/15` failing kernel negative controls (`lean/neg/neg_*.lean`).
- **Chrome-CDP `6/6` Zero-CDN Playground (`assets/proofdojo_interactive_lab.html`):** Strict CSP (`default-src 'none'`), `0` external URLs, `6/6` viewport×theme (`1440x900`, `768x1024`, `390x844` × `light`/`dark`) `0 px` overflow, `0` console/page errors, and live `184/184` JS parity (`r = 1.0`).
- **Anti-Goodhart Dual-TCB:** Ex-vendor Tier-1 (`Spec/{SecuritySpec,HoistedSpec,GarReflectedFySpec}.lean`) strictly `<= 5.0%` of project-owned LOC (verified by `scripts/trust_audit.py --self-test`, vendored `ConstellationCoreSingle.lean` `v2.4.0` excluded).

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
python scripts/sync_playground_vectors.py --root .
node scripts/qa_playground_cdp.mjs
$env:PYTHONPATH = 'src'
python -m proofdojo.cli curriculum --mastered 1,2,3,4,5,6 --retention-bps 9000
python -m proofdojo.cli lab learning-gar-fy --demo-exploit
python -m proofdojo.cli lab cert-mpc-cdt --demo-exploit
python -m proofdojo.cli verify-parity
pytest tests/ -v -p no:cacheprovider
ruff check --no-cache
python scripts/trust_audit.py --self-test --root .
```

## Phase 2 (Upstream Rust/C11 Crate Binding & `5/5` Palomar Seal)

See [docs/PHASE2_UPSTREAM_DIFFO_PALOMAR_BRIEF.md](docs/PHASE2_UPSTREAM_DIFFO_PALOMAR_BRIEF.md) for the clean `<60k` `/goal` launch brief binding live pinned `ZcashFoundation/frost`, `openmls/openmls`, and Linux `security/landlock` (C11 ASan+UBSan) with `5/5` Palomar `KERNEL_PARANOID` and `PASS_PREPUBLISH_READY`.

## Attribution, License & Disclosure

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; `company: null`; ORCID: `0009-0007-1081-324X`; `https://jordanendres.com`; GitHub `@inSeas0n`; HuggingFace `@jdendres93`).
- **AI Assistance Disclosure:** Architecture, proofs, and verification gates were directed and reviewed by Jordan D. Endres with AI assistance from Gemini 4 Neon (XHigh); all Z3 laws, Lean 4.37.0 theorems, negative controls, and Diffo parity checks are independently machine-verified.
- **License:** MIT (`LICENSE`).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Linux Landlock, Zcash Foundation FROST, OpenMLS, Gemini, or Google products denote third-party tools or standards evaluated, and all trademarks belong to their respective owners.
