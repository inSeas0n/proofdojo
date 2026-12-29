/-
  ProofDojo.NonVacuity — Constructive Non-Vacuity Inhabitants Across Pedagogy & All 8 Labs
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, 0 sorryAx, <= {propext}).
  Cures ESC-05 (CTCM-S1-02): every Tier-1 security & pedagogy predicate is inhabited by a
  concrete machine-checked witness pinned in `VerifyAxioms.lean` and `Challenge.lean`.
-/
import ProofDojo.Spec.SecuritySpec
import ProofDojo.Spec.HoistedSpec
import ProofDojo.Proofs.PedagogyProofs
import ProofDojo.Labs.OsLandlockLab
import ProofDojo.Labs.CryptoFrostLab
import ProofDojo.Labs.DecentMlsTreeKemLab
import ProofDojo.Labs.OsEbpfAlu32Lab
import ProofDojo.Labs.DecentBftQuorumLab
import ProofDojo.Labs.OsRealmWasiLab
import ProofDojo.Labs.DecentC2spPeerDasLab
import ProofDojo.Labs.LearningRlvrZpdLab
import ProofDojo.Labs.CertMpcCdtLab
import ProofDojo.Proofs.GarReflectedFyProofs

namespace ProofDojo.NonVacuity

open ProofDojo.Spec
open ProofDojo.Pedagogy
open ProofDojo.Labs.OsLandlock
open ProofDojo.Labs.CryptoFrost
open ProofDojo.Labs.DecentMls
open ProofDojo.Labs.OsEbpfAlu32
open ProofDojo.Labs.DecentBftQuorum
open ProofDojo.Labs.OsRealmWasi
open ProofDojo.Labs.DecentC2spPeerDas
open ProofDojo.Labs.LearningRlvrZpd
open ProofDojo.Labs.CertMpcCdt
open ProofDojo.GarReflectedFy

/-- Concrete ZPD-ready learner state & lesson witness. -/
def validLearnerState : LearnerState :=
  ⟨[1], [(1, 9200)]⟩

def validZpdLesson : LessonNode :=
  ⟨2, 1, [1], 8500⟩

/-- Concrete valid eBPF ALU32 register bounds witness (`v = 16`, `addImm = 8`, `bufLen = 64`). -/
def validEbpfBounds : RegBounds32 :=
  ⟨0, 31, 0, 31⟩

/-- Concrete valid BFT `n = 4, f = 1, q1 = q2 = 3` validator roster with 2 honest overlap nodes. -/
def validBftRoster4 : List ValidatorState :=
  [⟨false, true, true⟩, ⟨true, true, true⟩, ⟨true, true, true⟩, ⟨true, false, false⟩]

theorem nonvac_pedagogy_mastery :
    awardMastery true true 9200 8500 = true ∧
    MasteryGateSpec true true 9200 8500 :=
  ⟨rfl, awardMastery_sound true true 9200 8500 rfl⟩

theorem nonvac_pedagogy_zpd_ready :
    inZpdFrontier validLearnerState validZpdLesson = true :=
  rfl

theorem nonvac_os_landlock_transition :
    landlockTransitionSafe 15 7 15 3 = true ∧
    LandlockNoEscalation 15 (restrictSelf 15 (abiMaskSanitize 7 15)) :=
  ⟨rfl, (landlockTransitionSafe_sound 15 7 15 3 rfl).1⟩

theorem nonvac_crypto_frost_aggregate :
    frostAggregateSafe 2 3 [⟨1, true⟩, ⟨2, true⟩] true .fresh = true :=
  rfl

theorem nonvac_decent_mls_commit :
    mlsCommitSafe ⟨0, 1, 4, 3, true, true, true, true⟩ = true ∧
    MlsCommitSafe 0 1 4 3 true true true true :=
  ⟨rfl, mlsCommitSafe_sound ⟨0, 1, 4, 3, true, true, true, true⟩ rfl⟩

theorem nonvac_os_ebpf_alu32_safe :
    ebpfAlu32AccessSafe validEbpfBounds 8 64 = true ∧
    validEbpfBounds.Contains 16 ∧
    alu32AddWrap 16 8 < 64 := by
  have hc : validEbpfBounds.Contains 16 :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hsafe : ebpfAlu32AccessSafe validEbpfBounds 8 64 = true := rfl
  have hconc := ebpfAlu32AccessSafe_concrete_in_bounds validEbpfBounds 8 64 16 hsafe hc
  exact ⟨hsafe, hc, hconc.2.1⟩

theorem nonvac_decent_bft_quorum_safe :
    bftQuorumSafe 4 1 3 3 = true ∧
    BftQuorumIntersectionSpec 4 1 3 3 ∧
    1 ≤ honestOverlapCount validBftRoster4 :=
  ⟨rfl, bftQuorumSafe_sound 4 1 3 3 rfl,
   bft_honest_overlap_pos validBftRoster4 1 (by decide) (by decide)⟩

theorem nonvac_os_realm_wasi :
    realmWasiAdmit ⟨true, true, true, 0, 255, 15, 15, 0⟩ = true ∧
    RealmWasiIsolationSpec true true true 0 15 (wasiCapAttenuate 255 15) 0 :=
  ⟨rfl, realmWasi_admit_implies_isolation ⟨true, true, true, 0, 255, 15, 15, 0⟩ rfl⟩

theorem nonvac_decent_c2sp_peerdas :
    c2spPeerDasAdmit ⟨7, 2, 5, 5, 0, 1, 100, 120, true, 64, 16, 16, 16⟩ = true ∧
    C2spPeerDasSpec 7 2 5 5 0 1 100 120 true 64 16 16 :=
  ⟨rfl, c2sp_admit_implies_anti_split_view_and_das ⟨7, 2, 5, 5, 0, 1, 100, 120, true, 64, 16, 16, 16⟩ rfl⟩

theorem nonvac_learning_rlvr_zpd :
    rlvrZpdMasteryAdmit
      ⟨true, true, true, 1000000, 20, 4000000, 5000000⟩
      ⟨true, 7, 15, 500, 510, 50, true, true⟩ = true ∧
    RlvrEProcessSpec true true true 1000000 20 (rlvrWealthNext ⟨true, true, true, 1000000, 20, 4000000, 5000000⟩) ∧
    TeachingZpdSpec true (missingPrereqMask ⟨true, 7, 15, 500, 510, 50, true, true⟩) 500 510 50 true true :=
  have hs := rlvrZpd_mastery_admit_sound
    ⟨true, true, true, 1000000, 20, 4000000, 5000000⟩
    ⟨true, 7, 15, 500, 510, 50, true, true⟩ rfl
  ⟨rfl, hs.1, hs.2⟩

theorem nonvac_cert_mpc_cdt :
    certMpcCdtAdmit validCertMpcCdtState = true ∧
    CdtMemfdSpec validCertMpcCdtState.allowSeal validCertMpcCdtState.payloadLen validCertMpcCdtState.maxLen
      (memfdWritePermitted validCertMpcCdtState.sealMask)
      (memfdResizePermitted validCertMpcCdtState.sealMask)
      (memfdResealPermitted validCertMpcCdtState.sealMask)
      (rightsSubset validCertMpcCdtState.claimedChildRights validCertMpcCdtState.parentRights)
      (cdtNoDanglingAliases (cdtRevoke validCertMpcCdtState.cdtNodes validCertMpcCdtState.revokeTarget)
        validCertMpcCdtState.revokeTarget) ∧
    SpdzM61Spec M61 validCertMpcCdtState.a validCertMpcCdtState.b validCertMpcCdtState.c
      validCertMpcCdtState.x validCertMpcCdtState.y validCertMpcCdtState.alpha
      validCertMpcCdtState.openedVal validCertMpcCdtState.openedMac
      (beaverEvalMod M61 validCertMpcCdtState.a validCertMpcCdtState.b validCertMpcCdtState.c
        validCertMpcCdtState.x validCertMpcCdtState.y) ∧
    VcgDsicSpec validCertMpcCdtState.wOtherIn validCertMpcCdtState.wOtherOut
      (vcgUtilityInt validCertMpcCdtState.trueVal validCertMpcCdtState.trueVal
        validCertMpcCdtState.wOtherOut validCertMpcCdtState.wOtherIn)
      (vcgUtilityInt validCertMpcCdtState.trueVal validCertMpcCdtState.altBid
        validCertMpcCdtState.wOtherOut validCertMpcCdtState.wOtherIn) :=
  have hs := certMpcCdtAdmit_sound validCertMpcCdtState rfl
  ⟨rfl, hs.1, hs.2.1, hs.2.2⟩

/-- Combined non-vacuity inhabitant certifying Pedagogy ZPD + all 10 labs (Labs 1-10) simultaneously. -/
theorem proofdojo_nonvacuity_witness_all :
    MasteryGateSpec true true 9200 8500 ∧
    inZpdFrontier validLearnerState validZpdLesson = true ∧
    landlockTransitionSafe 15 7 15 3 = true ∧
    frostAggregateSafe 2 3 [⟨1, true⟩, ⟨2, true⟩] true .fresh = true ∧
    mlsCommitSafe ⟨0, 1, 4, 3, true, true, true, true⟩ = true ∧
    ebpfAlu32AccessSafe validEbpfBounds 8 64 = true ∧
    bftQuorumSafe 4 1 3 3 = true ∧
    garRoundSafe validGarRound = true ∧
    realmWasiAdmit ⟨true, true, true, 0, 255, 15, 15, 0⟩ = true ∧
    c2spPeerDasAdmit ⟨7, 2, 5, 5, 0, 1, 100, 120, true, 64, 16, 16, 16⟩ = true ∧
    rlvrZpdMasteryAdmit
      ⟨true, true, true, 1000000, 20, 4000000, 5000000⟩
      ⟨true, 7, 15, 500, 510, 50, true, true⟩ = true ∧
    certMpcCdtAdmit validCertMpcCdtState = true :=
  ⟨nonvac_pedagogy_mastery.2,
   nonvac_pedagogy_zpd_ready,
   nonvac_os_landlock_transition.1,
   nonvac_crypto_frost_aggregate,
   nonvac_decent_mls_commit.1,
   nonvac_os_ebpf_alu32_safe.1,
   nonvac_decent_bft_quorum_safe.1,
   nonvac_gar_admissible_round.2.1,
   nonvac_os_realm_wasi.1,
   nonvac_decent_c2sp_peerdas.1,
   nonvac_learning_rlvr_zpd.1,
   nonvac_cert_mpc_cdt.1⟩

end ProofDojo.NonVacuity
