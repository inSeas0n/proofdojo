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

# ProofDojo (`v1.1.0`)

**Machine-Verified 6-Pillar Trust & Mastery Engine (`OS · Learning · Teaching · Cryptography · Decentralized Technologies · Open Source`)**

ProofDojo converges a Pure-`Init` Lean `4.37.0` + Z3 `5.1.0` + zero-crate Rust/WASM + WSL2 Linux `6.18.58` C11 ASan+UBSan **Pedagogy, ZPD & FSRS-Retention Mastery Kernel** with **15** unified `BugInjection` Socratic labs and a standalone zero-CDN 15-lab live-`.wasm` workbench (`assets/proofdojo_interactive_lab.html`):

1. **OS — Lab 1 (`OsLandlockLab`):** Linux **Landlock LSM** hierarchical capability monotonicity (`restrictSelf`, arbitrary `foldl` chains, cross-mount `rename`, unknown-ABI sanitization; `H1`).
2. **Crypto × Decentralized — Lab 2 (`CryptoFrostLab`):** **RFC 9591 FROST** threshold Schnorr signatures (`t`-of-`n` quorum, distinct signers, commitment binding, single-use nonce zeroization, identifiable abort; `H2`).
3. **Decentralized × Crypto — Lab 3 (`DecentMlsTreeKemLab`):** **RFC 9420 MLS TreeKEM** asynchronous group commits (`2n - 1` tree bounds, parent-hash integrity, FS erasure, PCS entropy, epoch monotonicity; `H3`).
4. **OS × Open Source — Lab 4 (`OsEbpfAlu32Lab`):** Linux **eBPF Verifier ALU32** bounds refinement vs signed/unsigned wraparound & CVE-class sign-extension confusion disproof (`H4`).
5. **Decentralized × Crypto — Lab 5 (`DecentBftQuorumLab`):** **BFT `n >= 3f + 1` Quorum Intersection** (`q1 + q2 > n + f` honest overlap, plus minimal & parametric `q = 2f` split-brain disproofs; `H5`).
6. **Learning × Teaching × OSS — Lab 6 (`GarReflectedFyProofs` + `c_gar_fy/gar_fy_engine.c`):** **GAR** (`arXiv:2510.11769`) kernel-only mastery credit & zero-sum band conservation + **Reflected Fenchel-Young** (`arXiv:2612.30058`) 3-gap identity & split-conformal coverage (`M01–M04`, 3-way Lean/C11/Python parity).
7. **OS — Lab 7 (`OsRealmWasiLab`, VeriEpoch):** **Confidential Realm Attestation** (RIM/REM, debug-off, 0 host aliases) + **WASI 16-bit transitive capability attenuation** (`H6`).
8. **Crypto × Decentralized — Lab 8 (`DecentC2spPeerDasLab`, VeriEpoch):** **C2SP anti-split-view witness quorum**, RFC 6962 `0x00`/`0x01` separation, and **EIP-7594 PeerDAS** exact integer sampling (`H7`).
9. **Learning × Teaching — Lab 9 (`LearningRlvrZpdLab`, VeriEpoch):** **Anytime-Valid `e`-Process RLVR** Ville stopping + unkilled-mutant `e = 0` veto + **Q-Matrix Rasch ZPD** diagnostic blame (`H8`).
10. **All 6 Pillars × Kernel #6 — Lab 10 (`VeriWorldControlLab`, Pillar 47):** Unified **VeriWorldControl** six-pillar synthesis + Kernel #6 `TrustedClosure` (`H9`).
11. **Decentralized × Learning — Lab 11 (`DecentCoopProofPoolLab`, Pillar 49):** **Cooperative Proof-Pool Reciprocity** (solo-dominance break-even, N-way Sybil non-amplification, kernel-receipt credit, advisor non-interference; `H10`).
12. **OS × Crypto × Decentralized — Lab 12 (`CertMpcCdtLab`, Pillar 48):** **CertKernelMPC** uniting seL4 CDT, `memfd_seal` `0xF`, `F_{M_61}` SPDZ Beaver/MAC, hybrid PQ combiner, FormalEcon VCG DSIC/IR, and escrow (`H11`).
13. **All 6 Pillars — Lab 13 (`RealCodeCvePedagogyLab`, Pillar 52):** **Real-Code CVE Pedagogy** (anti-peek commit-before-reveal, Doignon-Falmagne outer-fringe, split-conformal + Wilson ZPD, 5 real-code CVE pillars; `H12`).
14. **All 6 Pillars × Live `.wasm` + C11 — Lab 14 (`ProofCarryingExecKernelLab`, Pillar 53):** **Proof-Carrying Execution Kernel** imported directly from vendored Pillar 53 (`0` new `Spec/` LOC) uniting triple-jailed Linux `memfd_seal` `0xF` + Landlock + seccomp-BPF 8-opcode bytecode VM (`c_sandbox/pcek_sandbox.c`), domain-separated SHA-256 + strict RFC 8032 Ed25519 + RFC 6962 Merkle + C2SP TLog quorum + exact integer FSRS + Refuto K8 trap + Portable Mastery Receipts (`rust_kernel/`, `#![forbid(unsafe_code)]`, `0` external crates, `58,607 B` `.wasm`), Counterexample-Before-Proof unlock, and Palomar `8/8` (`H13`, 6/6 ablations).
15. **All 6 Pillars × Post-Quantum Crypto — Lab 15 (`PqcProofAttestLab`, Pillar 54):** **NIST FIPS 203 ML-KEM + Proof-Carrying Attestation** imported directly from vendored Pillar 54 (`0` new `Spec/` LOC) certifying constant-time Barrett `Compress_d` across all `3,329` residues (`d ∈ {1,4,5,10,11}`), `d=10` `x=2079` bias sharpness (`640 != 639`), §7.2 canonical `ek < 3329`, §7.3 FO implicit rejection, KyberSlash zero-`div` ELF gate, zero-dep in-toto v1 DSSE + RFC 6962 + `n >= 3f+1` BFT witness admission, and Anti-Peek Socratic credit (`H14`, 4/4 ablations).

## Architecture & Verification Guarantees

- **Pure-`Init` Lean `4.37.0` & Palomar `7/7` + `8/8` Seal:** `301` audited public theorems (`182` zero-axiom `[]`, `119` `[propext]`; `0` Mathlib, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 native_decide`), mirrored in `lean/Challenge.lean` and `comparator.json`, passing **5/5 `KERNEL_PARANOID`** (`lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`), **Kernel #6 `#trusted_closure`** (`0` smuggled), **Kernel #7 `QED_LEAF`** (`0` violations), and standalone **`palomar-verify` Kernel #8 Refuto** (`0` vacuous). Consumes verbatim vendored `ConstellationCoreSingle.lean v4.2.0` (`54` pillars, `1,903` theorems, `1,985,204 B`, `45,099` lines, pinned in `artifacts/constellation_core_pin.json`, excluded from Tier-1).
- **4-Way Bit-Exact Parity (`r = 1.0`) & C3/A Diffo:** `274` deterministic Lean-emitted vectors (`210` in `artifacts/golden_vectors.json` + `64` in `artifacts/gar_fy_golden_vectors.json`) verified with `0` mismatches, including live 4-way Pillar-53 parity (`scripts/verify_pcek_4way_parity.py --check`, `15/15` 4-way cases covering OS/SHA-256, 8-opcode VM `prog1=42`/`prog2=184`/`fuel=0 -> OutOfFuel`, and OS Triple-Jail + `16/16` bundle scenarios) across Lean `4.37.0`, zero-crate Rust native (`pcek_cli`), compiled `.wasm` (`pcek_wasm.wasm`), and triple-jailed WSL2 Linux `6.18.58` C11 ASan+UBSan (`c_sandbox/pcek_sandbox.c`), plus Diffo Check #7 mutation controls (`FAIL_PARITY_MISMATCH`).
- **18/18 Isolated TempDir Patch Mutants & 30/30 Negative Controls:** `12/12` `m01..m12` CVE-reintroduction patches (`artifacts/cve_reintro_spec.json`) + `6/6` `m13..m18` C11/Rust/WASM Pillar-53 patches (`scripts/run_pcek_mutants.py --check`, `PASS_BUG_CAUGHT`, `live_repo_unchanged == true`), `14/14` engine TempDir mutants, `14` zero-axiom `BugCert` disproof suites (`H1–H14`), `17` `NonVacuity` inhabitants, `30/30` failing kernel negative controls (`lean/neg/neg_*.lean`), and `24/24` Z3 pre-lock laws (`PD01–PD24`, `99/99` guards).
- **Standalone Zero-CDN 15-Lab Live-`.wasm` Playground (`assets/proofdojo_interactive_lab.html`):** Embeds real compiled zero-crate Rust `pcek_wasm.wasm` (`58,607 B`, `25` exports, pinned in `artifacts/wasm_kernel_pin.json` via `scripts/build_wasm_workbench.py --check`), `0` external `http(s)://` URLs, Chrome CDP verified (`scripts/qa_workbench_cdp.mjs --check`) across `6/6` viewports × themes (`1440x900`, `1024x768`, `390x844` × light/dark, `0 px` overflow, `0` errors), executing live `.wasm` 8-opcode VM (`42`/`184`/`OutOfFuel`), Kernel #8 Refuto vacuity traps (`v01`/`v02`/`v03`/`clean`), Lab 15 FIPS 203 ML-KEM Barrett `x=2079` + KyberSlash H14 drills, and Offline Portable Cryptographic Mastery Receipts verified bit-exact with `python -m proofdojo.cli verify-receipt`.
- **Anti-Goodhart Dual-TCB:** Ex-vendor Tier-1 (`Spec/*.lean`: `371` LOC, `+0` new `Spec/` LOC across Labs 10–15) strictly `<= 5.0%` of project-owned LOC (`2.4226%`, `371 / 15,314` LOC; `0.7131%` inclusive of `36,714` stripped LOC vendored 54-pillar canon).

## Quickstart (`0 B` GPU)

```powershell
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'
python scripts/verify_proofdojo_z3_laws.py
Push-Location lean
lake build
lake env lean -D warningAsError=true -D warn.sorry=true Challenge.lean
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
Pop-Location
$env:PYTHONPATH = 'src'
python -m proofdojo.cli lab proof-carrying-exec-kernel --demo-exploit
python -m proofdojo.cli verify-parity
python scripts/verify_pcek_4way_parity.py --check
python scripts/run_pcek_mutants.py --check
python scripts/build_wasm_workbench.py --check
python scripts/run_wsl_c11_checks.py --target all --tamper-test
node scripts/qa_workbench_cdp.mjs --check
pytest tests/ -v -p no:cacheprovider
python scripts/trust_audit.py --self-test --root .
```

## Attribution, License & Disclosure

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; `company: null`; ORCID: `0009-0007-1081-324X`; `https://jordanendres.com`; GitHub `@inSeas0n`; HuggingFace `@jdendres93`).
- **AI Assistance Disclosure:** Architecture, proofs, and verification gates were directed and reviewed by Jordan D. Endres with AI assistance from Gemini 4 Neon (XHigh); all Z3 laws, Lean 4.37.0 theorems, negative controls, 4-way parity checks, mutants, and Palomar 7/7 replays are independently machine-verified.
- **License:** MIT (`LICENSE`).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Linux Landlock, `memfd_seal`, seccomp, Zcash Foundation FROST, OpenMLS, Gemini, or Google products denote third-party tools or standards evaluated, and all trademarks belong to their respective owners.
