/-
  ProofDojo.Labs.PqcProofAttestLab — Lab 15 (v1.1.0 Post-Quantum Proof-Carrying Attestation):
  NIST FIPS 203 (ML-KEM, q = 3329) Constant-Time Barrett Compression across all 5 widths
  d in {1, 4, 5, 10, 11}, exact decryption noise margin [-832, +831] & sharp +832 flip,
  perturbed d=10 bias counterexample at x = 2079, §7.2 canonical ByteDecode_12 (< 3329),
  §7.3 Fujisaki-Okamoto implicit rejection, zero-dep in-toto v1 DSSE PAE + RFC 6962
  0x00/0x01 Merkle + n >= 3f+1 BFT witness proof-carrying admission (0 hardware div/idiv
  KyberSlash gate, Linux Landlock + memfd F_SEAL_WRITE, Palomar 8/8 K8 = 0), Anti-Peek
  Socratic pedagogy, and ProofDojo `MasteryGateSpec` coupling.

  CRITICAL DUAL-TCB RULE: Consumes Pillar 54 (`ConstellationCore.ProofCarryingPqcAttest`)
  directly from vendored `Vendor.ConstellationCoreSingle` (`0` new `ProofDojo/Spec/` LOC!).
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}.
  Palomar Kernel #6 Isolation: ZERO `def`/`structure`/`inductive` in this file.
-/
import Vendor.ConstellationCoreSingle
import ProofDojo.Spec.SecuritySpec
import ProofDojo.Spec.HoistedSpec
import ProofDojo.Proofs.PedagogyProofs

namespace ProofDojo.Labs.PqcProofAttest

open ConstellationCore.ProofCarryingPqcAttest

/-- Pillar 54 Bridge 1: Constant-time Barrett compression equals exact FIPS 203 `Compress_d`
    across all `3,329` residues and all 5 widths `d in {1, 4, 5, 10, 11}` (`[]`). -/
theorem pqc_barrett_compress_exact_all_d_bridge (w : PqcCompressWidth) (x : Nat)
    (hx : x < PQC_MLKEM_Q) :
    pqcCompressBarrettCT w x = pqcCompressExact w x :=
  pqc_barrett_compress_exact_all_d w x hx

/-- Pillar 54 Bridge 2: Decompression distortion after constant-time Barrett compression stays
    within `pqcDistortionCap w` across all residues and widths (`[]`). -/
theorem pqc_decompress_compress_distortion_bound_bridge (w : PqcCompressWidth) (x : Nat)
    (hx : x < PQC_MLKEM_Q) :
    pqcCircDistModQ x (pqcDecompress w (pqcCompressBarrettCT w x)) ≤ pqcDistortionCap w :=
  pqc_decompress_compress_distortion_bound w x hx

/-- Pillar 54 Bridge 3: Exact FIPS 203 decryption noise margin `-832 <= e <= +831` recovers both bits (`[]`). -/
theorem pqc_noise_margin_recovery_bridge (eShift : Nat) (he : eShift ≤ 1663) :
    pqcCompressExact .d1 ((PQC_MLKEM_Q + eShift - 832) % PQC_MLKEM_Q) = 0 ∧
    pqcCompressExact .d1 ((1665 + PQC_MLKEM_Q + eShift - 832) % PQC_MLKEM_Q) = 1 :=
  pqc_noise_margin_recovery eShift he

/-- Pillar 54 Bridge 4: Sharpness counterexample — noise `e = +832` flips bit `1` to `0` (`[]`). -/
theorem pqc_noise_margin_sharp_flip_bridge :
    pqcCompressExact .d1 ((1665 + 832) % PQC_MLKEM_Q) = 0 :=
  pqc_noise_margin_sharp_flip

/-- Pillar 54 Bridge 5: Perturbed `d = 10` Barrett bias (`1665 -> 1664`) diverges at `x = 2079` (`640 != 639`) (`[]`). -/
theorem pqc_barrett_d10_bias_mutant_witness_bridge :
    pqcCompressExact .d10 2079 = 640 ∧
    (((2079 * 2 ^ 10 + 1664) * 1290167) / (2 ^ 32)) % (2 ^ 10) = 639 :=
  pqc_barrett_d10_bias_mutant_witness

/-- Pillar 54 Bridge 6: FIPS 203 §7.2 boolean canonical `ek` check holds iff every coefficient `< 3329` (`[]`). -/
theorem pqc_ek_canonical_iff_lt_3329_bridge (cs : List Nat) :
    pqcEkAllCanonicalB cs = true ↔ PqcEkAllCanonical cs :=
  pqc_ek_canonical_iff_lt_3329 cs

/-- Pillar 54 Bridge 7: Concrete §7.2 accept/reject witness (`[0, 17, 1664, 3328]` vs `3329`, `4095`) (`[]`). -/
theorem pqc_ek_rejects_noncanonical_witness_bridge :
    pqcEkAllCanonicalB [0, 17, 1664, 3328] = true ∧
    pqcEkAllCanonicalB [3329, 0] = false ∧
    pqcEkAllCanonicalB [0, 4095] = false :=
  pqc_ek_rejects_noncanonical_witness

/-- Pillar 54 Bridge 8: FIPS 203 §7.3 FO selector returns `kBar` on matching ciphertext (`[]`). -/
theorem pqc_fo_select_valid_returns_kbar_bridge (ct kBar kRej : List Nat) :
    pqcFoSelect ct ct kBar kRej = kBar :=
  pqc_fo_select_valid_returns_kbar ct kBar kRej

/-- Pillar 54 Bridge 9: FIPS 203 §7.3 FO selector returns implicit reject key `kRej` on mismatch (`[]`). -/
theorem pqc_fo_select_tampered_returns_implicit_reject_bridge (ct ctPrime kBar kRej : List Nat)
    (hne : ct ≠ ctPrime) :
    pqcFoSelect ct ctPrime kBar kRej = kRej :=
  pqc_fo_select_tampered_returns_implicit_reject ct ctPrime kBar kRej hne

/-- Pillar 54 Bridge 10: RFC 6962 `0x00` leaf and `0x01` inner-node preimages are disjoint (`[]`). -/
theorem pqc_rfc6962_leaf_node_disjoint_bridge (leaf left right : List Nat) :
    pqcRfc6962LeafPreimage leaf ≠ pqcRfc6962NodePreimage left right :=
  pqc_rfc6962_leaf_node_disjoint leaf left right

/-- Pillar 54 Bridge 11: Distinct in-toto DSSE payload-type lengths produce distinct PAE preimages (`[]`). -/
theorem pqc_dsse_pae_distinct_type_len_bridge (t1 t2 p1 p2 : List Nat)
    (hne : t1.length ≠ t2.length) :
    pqcDssePaePreimage t1 p1 ≠ pqcDssePaePreimage t2 p2 :=
  pqc_dsse_pae_distinct_type_len t1 t2 p1 p2 hne

/-- Pillar 54 Bridge 12: General `n >= 3f+1` BFT distinct-witness quorum intersection (`[propext]`). -/
theorem pqc_bft_distinct_witness_quorum_overlap_bridge (f n q1 q2 : Nat)
    (hn : 3 * f + 1 ≤ n) (hq1 : n ≤ q1 + f) (hq2 : n ≤ q2 + f) :
    n + (f + 1) ≤ q1 + q2 :=
  pqc_bft_distinct_witness_quorum_overlap f n q1 q2 hn hq1 hq2

/-- Pillar 54 Bridge 13: Passing `pqcAttestAdmit` certifies all 11 crypto, BFT, Palomar-8,
    KyberSlash zero-`div`, and Linux Landlock admission invariants (`[]`). -/
theorem pqc_attest_admit_sound_bridge (s : PqcAttestAdmissionState) (h : pqcAttestAdmit s = true) :
    s.subjectsDigestOk = true ∧
    s.dsseEd25519Ok = true ∧
    s.rfc6962MerkleOk = true ∧
    3 * s.maxByzantine + 1 ≤ s.totalWitnesses ∧
    s.totalWitnesses ≤ s.validDistinctSigners + s.maxByzantine ∧
    s.duplicateSigners = 0 ∧
    s.palomar8Passed = true ∧
    s.k8RefutoVacuous = 0 ∧
    s.elfDivInstructions = 0 ∧
    1 ≤ s.landlockAbi ∧
    s.memfdSealedWriteEperm = true :=
  pqc_attest_admit_sound s h

/-- Pillar 54 Bridge 14: Any hardware `div`/`idiv` instruction (`elfDivInstructions > 0`) fails closed (`[]`). -/
theorem pqc_attest_rejects_kyberslash_div_bridge (s : PqcAttestAdmissionState)
    (hdiv : 0 < s.elfDivInstructions) :
    pqcAttestAdmit s = false :=
  pqc_attest_rejects_kyberslash_div s hdiv

/-- Pillar 54 Bridge 15: Under-quorum witness count (`validDistinctSigners + f < n`) fails closed (`[]`). -/
theorem pqc_attest_rejects_underquorum_bridge (s : PqcAttestAdmissionState)
    (hunder : s.validDistinctSigners + s.maxByzantine < s.totalWitnesses) :
    pqcAttestAdmit s = false :=
  pqc_attest_rejects_underquorum s hunder

/-- Pillar 54 Bridge 16: Any Kernel #8 Refuto vacuity finding (`k8RefutoVacuous > 0`) fails closed (`[]`). -/
theorem pqc_attest_rejects_k8_vacuity_bridge (s : PqcAttestAdmissionState)
    (hvac : 0 < s.k8RefutoVacuous) :
    pqcAttestAdmit s = false :=
  pqc_attest_rejects_k8_vacuity s hvac

/-- Pillar 54 Bridge 17: Peeking before committing strictly forfeits Socratic credit (`[]`). -/
theorem pqc_socratic_peek_forfeits_credit_bridge (m : Nat) (att : PqcSocraticAttempt)
    (hpeek : att.peekedBeforeCommit = true) :
    pqcSocraticCredit att = false ∧ pqcSocraticMasteryStep m att = m :=
  pqc_socratic_peek_forfeits_credit m att hpeek

/-- Pillar 54 Bridge 18: Anti-peek mastery progression is bounded (`m <= step <= m + 1`) (`[]`). -/
theorem pqc_socratic_anti_peek_monotone_bridge (m : Nat) (att : PqcSocraticAttempt) :
    m ≤ pqcSocraticMasteryStep m att ∧ pqcSocraticMasteryStep m att ≤ m + 1 :=
  pqc_socratic_anti_peek_monotone m att

/-- Pillar 54 Bridge 19 (Project-Level Mastery Coupling): Jointly admitting `pqcMasterBundleAdmit`
    and ProofDojo's `awardMastery` certifies `ProofDojo.Spec.MasteryGateSpec` alongside KyberSlash
    zero-`div`, Palomar-8 K8=0, Landlock ABI >= 1, BFT quorum overlap, RFC 6962 separation,
    FIPS 203 canonical `ek < 3329`, and unpeeked Socratic mastery credit (`[propext]`). -/
theorem pqc_master_bundle_pedagogy_coupled_sound_bridge
    (b : PqcAttestMasterBundle) (leaf left right : List Nat)
    (proofOk bugCaught : Bool) (retBps minRetBps : Nat)
    (hPqc : pqcMasterBundleAdmit b = true)
    (hMast : ProofDojo.Pedagogy.awardMastery proofOk bugCaught retBps minRetBps = true) :
    ProofDojo.Spec.MasteryGateSpec proofOk bugCaught retBps minRetBps ∧
    (b.attest.elfDivInstructions = 0 ∧ b.attest.k8RefutoVacuous = 0 ∧ 1 ≤ b.attest.landlockAbi) ∧
    (b.attest.totalWitnesses + (b.attest.maxByzantine + 1) ≤
      b.attest.validDistinctSigners + b.attest.validDistinctSigners) ∧
    pqcRfc6962LeafPreimage leaf ≠ pqcRfc6962NodePreimage left right ∧
    PqcEkAllCanonical b.ekCoeffs ∧
    pqcSocraticCredit b.socratic = true :=
  ⟨ProofDojo.Pedagogy.awardMastery_sound proofOk bugCaught retBps minRetBps hMast,
   pqc_master_bundle_sound b leaf left right hPqc⟩

/-- Pillar 54 Bridge 20: Concrete non-vacuity witness for Lab 15 `canonicalPqcMasterBundle` (`[]`). -/
theorem pqc_master_nonvacuous_canonical_bridge :
    pqcMasterBundleAdmit canonicalPqcMasterBundle = true ∧
    pqcAttestAdmit canonicalPqcAttestState = true :=
  pqc_master_nonvacuous_canonical

end ProofDojo.Labs.PqcProofAttest
