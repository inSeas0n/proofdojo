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

# ProofDojo (`v0.2.0`)

**Machine-Verified 6-Pillar Trust & Mastery Engine (`OS · Learning · Teaching · Cryptography · Decentralized Technologies · Open Source`)**

ProofDojo combines a Pure-`Init` Lean `4.37.0` + Z3 `5.4.1` formally verified **Pedagogy, Zone-of-Proximal-Development (ZPD) & FSRS-Retention Mastery Kernel** with **5** executable real-world `BugInjection` Socratic labs and a standalone zero-CDN interactive playground (`assets/proofdojo_interactive_lab.html`):

1. **OS Pillar (`ProofDojo.Labs.OsLandlockLab`):** Linux **Landlock LSM** hierarchical capability monotonicity (`restrictSelf`, arbitrary `foldl` chains, cross-mount `rename` confinement, unknown-ABI fail-closed sanitization).
2. **Cryptography × Decentralized Pillar (`ProofDojo.Labs.CryptoFrostLab`):** **RFC 9591 FROST** threshold Schnorr signatures (`t`-of-`n` quorum validity, distinct signers, message+commitment binding factor, single-use nonce zeroization, identifiable abort).
3. **Decentralized × Cryptography Pillar (`ProofDojo.Labs.DecentMlsTreeKemLab`):** **RFC 9420 MLS TreeKEM** asynchronous group messaging (left-balanced `2n - 1` ratchet-tree bounds, parent-hash integrity, Forward Secrecy key erasure, Post-Compromise Security leaf entropy, single-commit epoch monotonicity).
4. **OS × Open Source × Teaching Pillar (`ProofDojo.Labs.OsEbpfAlu32Lab`):** Linux **eBPF Verifier 32-Bit Subregister ALU32** bounds refinement vs signed/unsigned wraparound (`u32_min/max`, `s32_min/max`, `BPF_JSGE` refinement soundness, and formal disproof of CVE-class ALU32 sign-extension confusion).
5. **Decentralized × Cryptography × Teaching Pillar (`ProofDojo.Labs.DecentBftQuorumLab`):** **Byzantine Fault-Tolerant `n >= 3f + 1` Quorum Intersection** (`q1 + q2 > n + f` honest-validator overlap preventing equivocation, plus exact minimal and parametric `q = 2f` split-brain counterexamples).

## Architecture & Verification Guarantees

- **Pure-`Init` Lean `4.37.0` & Palomar `C3/A` Seal:** `69` audited public theorems (`28` zero-axiom `[]`, `41` `[propext]`; `0` Mathlib, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 native_decide`), `lean/Challenge.lean`, `comparator.json`, `5/5 KERNEL_PARANOID` (`lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`), and pinned `artifacts/constellation_core_pin.json` (`v2.4.0`, excluded from Tier-1).
- **Z3 `14`-Law Pre-Lock (`PD01–PD14`):** `14/14` `PROVED_UNSAT` with `SAT` anti-vacuity and `44/44` (`100%`) strict guard necessity (`0` `Implies`).
- **`C3/A` Diffo Golden Parity:** `72` deterministic `ConstellationCore.WireJson.Golden` vectors emitted by Lean `4.37.0` and matched at `r = 1.0` (`0` mismatches) by `src/proofdojo/engine.py`, paired with a hard-negative tampered-mutant test (`FAIL_PARITY_MISMATCH`).
- **Constructive `BugInjection`, Non-Vacuity & Negative Controls:** `5` zero-axiom `ConstellationCore.BugCert` disproofs + non-vacuity separations (`H1` Landlock, `H2` FROST, `H3` MLS, `H4` eBPF ALU32, `H5` BFT `3f+1`), `8` concrete `ProofDojo.NonVacuity` inhabitants across Pedagogy + all 5 labs, and `6/6` failing kernel negative controls (`lean/neg/neg_*.lean`).
- **Standalone Zero-CDN Playground (`assets/proofdojo_interactive_lab.html`):** Light/dark interactive Socratic lab explorer covering all 5 labs, clean-vs-buggy toggles, live counterexample traces, and exact Lean theorem/axiom cards (`0` external scripts/stylesheets).
- **Anti-Goodhart Dual-TCB:** Ex-vendor Tier-1 `ProofDojo/Spec/SecuritySpec.lean` strictly `<= 5.0%` of project-owned LOC (`1.15%`, 34 / 2,962 LOC; `0.30%` inclusive of 8,493 LOC vendored canon).

## Quickstart (`0 B` GPU)

```powershell
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'
python scripts/verify_proofdojo_z3_laws.py
Push-Location lean
lake build
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
Pop-Location
$env:PYTHONPATH = 'src'
python -m proofdojo.cli curriculum --mastered 1,2,3 --retention-bps 9000
python -m proofdojo.cli lab os-ebpf-alu32 --demo-exploit
python -m proofdojo.cli lab decent-bft-quorum --demo-exploit
python -m proofdojo.cli verify-parity
pytest tests/ -v
python scripts/trust_audit.py --self-test --root .
```

## Phase 2 (Upstream Rust/C11 Crate Binding & `5/5` Palomar Seal)

See [docs/PHASE2_UPSTREAM_DIFFO_PALOMAR_BRIEF.md](docs/PHASE2_UPSTREAM_DIFFO_PALOMAR_BRIEF.md) for the clean `<60k` `/goal` launch brief binding live pinned `ZcashFoundation/frost`, `openmls/openmls`, and Linux `security/landlock` (C11 ASan+UBSan) with `5/5` Palomar `KERNEL_PARANOID` and `PASS_PREPUBLISH_READY`.

## Attribution, License & Disclosure

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; `company: null`; ORCID: `0009-0007-1081-324X`; `https://jordanendres.com`; GitHub `@inSeas0n`; HuggingFace `@jdendres93`).
- **AI Assistance Disclosure:** Architecture, proofs, and verification gates were directed and reviewed by Jordan D. Endres with AI assistance from Gemini 4 Neon (XHigh); all Z3 laws, Lean 4.37.0 theorems, negative controls, and Diffo parity checks are independently machine-verified.
- **License:** MIT (`LICENSE`).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Linux Landlock, Zcash Foundation FROST, OpenMLS, Gemini, or Google products denote third-party tools or standards evaluated, and all trademarks belong to their respective owners.
