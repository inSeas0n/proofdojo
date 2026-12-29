/-
  ProofDojo.BugInjection.PcekH13 — Lab 14 (Pillar 53) Constructive BugCert Disproofs &
  All 6 Non-Separability Pillar Ablation Disproofs.
  Consumes vendored `ConstellationCore.BugCert` & `ConstellationCore.ProofCarryingExecKernel`
  (v4.1.0, strictly zero-axiom `[]`, 0 new `ProofDojo/Spec/` LOC).
-/
import Vendor.ConstellationCoreSingle
import ProofDojo.Labs.ProofCarryingExecKernelLab

namespace ProofDojo.BugInjection

open ConstellationCore.BugCert
open ConstellationCore.ProofCarryingExecKernel

/-! ### H13 (Lab 14 — ProofCarryingExecKernel): Unsealed memfd / Bypassed Gate Disproof -/

/-- Buggy PCEK OS gate omits `memfd` `0xF` seal check (mirrors mutant `m13_c11_skip_memfd_seals`). -/
def buggyPcekBundleDropOsSeal (b : PcekBundle) : Bool :=
  b.os.noNewPrivs &&
  b.os.seccompEnabled &&
  b.os.deniedSyscallsBlocked &&
  b.os.sealedWriteDenied &&
  cryptoReceiptAdmit b.crypto &&
  tlogQuorumAdmit b.tlog &&
  learningMasteryAdmit b.learning &&
  teachingGateAdmit b.teaching &&
  ossPalomar7Admit b.oss

/-- Exploit witness: canonical PCEK bundle with `F_SEAL_WRITE` dropped (`seals := 7`). -/
def h13Witness : PcekBundle :=
  { canonicalPcekBundle with os := { canonicalPcekBundle.os with seals := 7 } }

def pcekRejectsExploit (gate : PcekBundle → Bool) (b : PcekBundle) : Bool :=
  !(gate b)

theorem h13_pcek_clean_rejects :
    pcekRejectsExploit pcekBundleAdmit h13Witness = true := rfl

theorem h13_pcek_buggy_accepts_exploit :
    pcekRejectsExploit buggyPcekBundleDropOsSeal h13Witness = false := rfl

theorem h13_pcek_disproof :
    ¬ (∀ b : PcekBundle, pcekRejectsExploit buggyPcekBundleDropOsSeal b = true) :=
  disproof_forall_bool (pcekRejectsExploit buggyPcekBundleDropOsSeal)
    h13Witness h13_pcek_buggy_accepts_exploit

theorem h13_pcek_nonvacuous :
    pcekRejectsExploit pcekBundleAdmit ≠ pcekRejectsExploit buggyPcekBundleDropOsSeal :=
  clean_ne_buggy_of_bool_witness
    (pcekRejectsExploit pcekBundleAdmit)
    (pcekRejectsExploit buggyPcekBundleDropOsSeal)
    h13Witness h13_pcek_clean_rejects h13_pcek_buggy_accepts_exploit

/-! ### H13 Six-Pillar Non-Separability Ablation Disproofs (Zero-Axiom `[]`) -/

/-- H13 Ablation 1 (OS): Dropping `F_SEAL_WRITE` (`seals := 7`) rejects `pcekBundleAdmit` while 5 other pillars stay `true`. -/
theorem h13_pcek_ablation_1_os_unsealed :
    let b := { canonicalPcekBundle with os := { canonicalPcekBundle.os with seals := 7 } }
    pcekBundleAdmit b = false ∧
    osSandboxAdmit b.os = false ∧
    cryptoReceiptAdmit b.crypto = true ∧
    tlogQuorumAdmit b.tlog = true ∧
    learningMasteryAdmit b.learning = true ∧
    teachingGateAdmit b.teaching = true ∧
    ossPalomar7Admit b.oss = true :=
  ablation_disproof_1_os_unsealed

/-- H13 Ablation 2 (Crypto): Malleable Ed25519 scalar (`sCanonical := false`) rejects `pcekBundleAdmit` while 5 other pillars stay `true`. -/
theorem h13_pcek_ablation_2_crypto_malleable :
    let b := { canonicalPcekBundle with crypto := { canonicalPcekBundle.crypto with sCanonical := false } }
    pcekBundleAdmit b = false ∧
    osSandboxAdmit b.os = true ∧
    cryptoReceiptAdmit b.crypto = false ∧
    tlogQuorumAdmit b.tlog = true ∧
    learningMasteryAdmit b.learning = true ∧
    teachingGateAdmit b.teaching = true ∧
    ossPalomar7Admit b.oss = true :=
  ablation_disproof_2_crypto_malleable

/-- H13 Ablation 3 (Decentralized): Duplicate witness (`duplicateWitnessCount := 1`) rejects `pcekBundleAdmit` while 5 other pillars stay `true`. -/
theorem h13_pcek_ablation_3_decent_dup_witness :
    let b := { canonicalPcekBundle with tlog := { canonicalPcekBundle.tlog with duplicateWitnessCount := 1 } }
    pcekBundleAdmit b = false ∧
    osSandboxAdmit b.os = true ∧
    cryptoReceiptAdmit b.crypto = true ∧
    tlogQuorumAdmit b.tlog = false ∧
    learningMasteryAdmit b.learning = true ∧
    teachingGateAdmit b.teaching = true ∧
    ossPalomar7Admit b.oss = true :=
  ablation_disproof_3_decent_dup_witness

/-- H13 Ablation 4 (Learning): Missing prerequisite (`masteredMask := 3`) rejects `pcekBundleAdmit` while 5 other pillars stay `true`. -/
theorem h13_pcek_ablation_4_learning_missing_prereq :
    let b := { canonicalPcekBundle with learning := { canonicalPcekBundle.learning with masteredMask := 3 } }
    pcekBundleAdmit b = false ∧
    osSandboxAdmit b.os = true ∧
    cryptoReceiptAdmit b.crypto = true ∧
    tlogQuorumAdmit b.tlog = true ∧
    learningMasteryAdmit b.learning = false ∧
    teachingGateAdmit b.teaching = true ∧
    ossPalomar7Admit b.oss = true :=
  ablation_disproof_4_learning_missing_prereq

/-- H13 Ablation 5 (Teaching): Skipping counterexample (`counterexampleTriggered := false`) rejects `pcekBundleAdmit` & zeroes credit while 5 other pillars stay `true`. -/
theorem h13_pcek_ablation_5_teaching_skip_counterexample :
    let b := { canonicalPcekBundle with teaching := { canonicalPcekBundle.teaching with counterexampleTriggered := false } }
    pcekBundleAdmit b = false ∧
    osSandboxAdmit b.os = true ∧
    cryptoReceiptAdmit b.crypto = true ∧
    tlogQuorumAdmit b.tlog = true ∧
    learningMasteryAdmit b.learning = true ∧
    teachingGateAdmit b.teaching = false ∧
    pcekTeachingCredit b.teaching = 0 ∧
    ossPalomar7Admit b.oss = true :=
  ablation_disproof_5_teaching_skip_counterexample

/-- H13 Ablation 6 (Open Source): Kernel #6 smuggle (`k6SmuggledCount := 1`) rejects `pcekBundleAdmit` while 5 other pillars stay `true`. -/
theorem h13_pcek_ablation_6_oss_k6_smuggle :
    let b := { canonicalPcekBundle with oss := { canonicalPcekBundle.oss with k6SmuggledCount := 1 } }
    pcekBundleAdmit b = false ∧
    osSandboxAdmit b.os = true ∧
    cryptoReceiptAdmit b.crypto = true ∧
    tlogQuorumAdmit b.tlog = true ∧
    learningMasteryAdmit b.learning = true ∧
    teachingGateAdmit b.teaching = true ∧
    ossPalomar7Admit b.oss = false :=
  ablation_disproof_6_oss_k6_smuggle

end ProofDojo.BugInjection
