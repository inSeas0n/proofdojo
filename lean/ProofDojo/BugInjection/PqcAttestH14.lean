/-
  ProofDojo.BugInjection.PqcAttestH14 — Lab 15 (Pillar 54) Constructive BugCert Disproofs &
  4 Non-Separability Pillar Ablation Disproofs.
  Consumes vendored `ConstellationCore.BugCert` & `ConstellationCore.ProofCarryingPqcAttest`
  (v4.2.0, strictly zero-axiom `[]`, 0 new `ProofDojo/Spec/` LOC).
-/
import Vendor.ConstellationCoreSingle
import ProofDojo.Labs.PqcProofAttestLab

namespace ProofDojo.BugInjection

open ConstellationCore.BugCert
open ConstellationCore.ProofCarryingPqcAttest

/-! ### H14 (Lab 15 — ProofCarryingPqcAttest): KyberSlash Hardware `div` Bypass Disproof -/

/-- Buggy PQC attestation gate omits the `elfDivInstructions == 0` KyberSlash check. -/
def buggyPqcBundleDropZeroDiv (b : PqcAttestMasterBundle) : Bool :=
  let s := b.attest
  s.subjectsDigestOk &&
  s.dsseEd25519Ok &&
  s.rfc6962MerkleOk &&
  Nat.ble (3 * s.maxByzantine + 1) s.totalWitnesses &&
  Nat.ble s.totalWitnesses (s.validDistinctSigners + s.maxByzantine) &&
  Nat.beq s.duplicateSigners 0 &&
  s.palomar8Passed &&
  Nat.beq s.k8RefutoVacuous 0 &&
  Nat.ble 1 s.landlockAbi &&
  s.memfdSealedWriteEperm &&
  pqcEkAllCanonicalB b.ekCoeffs &&
  pqcSocraticCredit b.socratic

/-- Exploit witness: canonical PQC bundle with 1 hardware `div` instruction (`elfDivInstructions := 1`). -/
def h14Witness : PqcAttestMasterBundle :=
  { canonicalPqcMasterBundle with
    attest := { canonicalPqcAttestState with elfDivInstructions := 1 } }

def pqcAttestRejectsExploit (gate : PqcAttestMasterBundle → Bool) (b : PqcAttestMasterBundle) : Bool :=
  !(gate b)

theorem h14_pqc_clean_rejects :
    pqcAttestRejectsExploit pqcMasterBundleAdmit h14Witness = true := rfl

theorem h14_pqc_buggy_accepts_exploit :
    pqcAttestRejectsExploit buggyPqcBundleDropZeroDiv h14Witness = false := rfl

theorem h14_pqc_disproof :
    ¬ (∀ b : PqcAttestMasterBundle, pqcAttestRejectsExploit buggyPqcBundleDropZeroDiv b = true) :=
  disproof_forall_bool (pqcAttestRejectsExploit buggyPqcBundleDropZeroDiv)
    h14Witness h14_pqc_buggy_accepts_exploit

theorem h14_pqc_nonvacuous :
    pqcAttestRejectsExploit pqcMasterBundleAdmit ≠ pqcAttestRejectsExploit buggyPqcBundleDropZeroDiv :=
  clean_ne_buggy_of_bool_witness
    (pqcAttestRejectsExploit pqcMasterBundleAdmit)
    (pqcAttestRejectsExploit buggyPqcBundleDropZeroDiv)
    h14Witness h14_pqc_clean_rejects h14_pqc_buggy_accepts_exploit

/-! ### H14 Four-Axis Non-Separability Ablation Disproofs (Zero-Axiom `[]`) -/

/-- H14 Ablation 1 (KyberSlash): Reintroducing 1 ELF `div` instruction collapses `pqcMasterBundleAdmit`. -/
theorem h14_pqc_ablation_1_kyberslash_div :
    pqcMasterBundleAdmit
      { canonicalPqcMasterBundle with
        attest := { canonicalPqcAttestState with elfDivInstructions := 1 } } = false :=
  pqc_ablation_1_kyberslash_div

/-- H14 Ablation 2 (FIPS 203 §7.2): Non-canonical coefficient `3329` collapses `pqcMasterBundleAdmit`. -/
theorem h14_pqc_ablation_2_noncanon_ek :
    pqcMasterBundleAdmit
      { canonicalPqcMasterBundle with ekCoeffs := [0, 3329] } = false :=
  pqc_ablation_2_noncanon_ek

/-- H14 Ablation 3 (BFT Witness Quorum): Under-quorum `2 < 3` (`n=4, f=1`) collapses `pqcMasterBundleAdmit`. -/
theorem h14_pqc_ablation_3_bft_underquorum :
    pqcMasterBundleAdmit
      { canonicalPqcMasterBundle with
        attest := { canonicalPqcAttestState with validDistinctSigners := 2 } } = false :=
  pqc_ablation_3_bft_underquorum

/-- H14 Ablation 4 (Anti-Peek Socratic): Peeking before commit collapses `pqcMasterBundleAdmit`. -/
theorem h14_pqc_ablation_4_socratic_peek :
    pqcMasterBundleAdmit
      { canonicalPqcMasterBundle with
        socratic := { canonicalPqcMasterBundle.socratic with peekedBeforeCommit := true } } = false :=
  pqc_ablation_4_socratic_peek

end ProofDojo.BugInjection
