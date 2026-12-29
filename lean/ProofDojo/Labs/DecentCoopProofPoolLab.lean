/-
  ProofDojo.Labs.DecentCoopProofPoolLab — Lab 11 (Decentralized × Learning Pillar, Engram Seed 1):
  Decentralized Cooperative Proof-Pool Reciprocity, Solo-Dominance Break-Even Law,
  Sybil-Split Non-Amplification, Deterministic Kernel-Receipt Credit Admission, and
  Advisor Non-Interference bridging directly to `ConstellationCore.CoopPoolReciprocity` (v4.0.0).

  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}.
  Palomar Kernel #6 Isolation: ZERO `def`/`structure`/`inductive` in this file; every statement
  references only vendored `ConstellationCore.CoopPoolReciprocity`, `ConstellationCore.TrustedClosure`,
  and `Init` (`0` new `ProofDojo/Spec/` LOC!).
-/
import Vendor.ConstellationCoreSingle

namespace ProofDojo.Labs.DecentCoopProofPool

open ConstellationCore.CoopPoolReciprocity
open ConstellationCore.TrustedClosure

/-- Exact Solo-Dominance Break-Even Law bridged directly from `ConstellationCore v4.0.0`. -/
theorem coopPool_solo_dominance_breakeven_bridge (k work overhead : Nat) (hk : 1 ≤ k) :
    work + k * overhead < k * work ↔ k * overhead < (k - 1) * work :=
  coopPool_solo_dominance_breakeven k work overhead hk

/-- Executable `coopPoolBeatsSolo` characterization bridged from `ConstellationCore v4.0.0`. -/
theorem coopPool_beats_solo_iff_bridge (k work overhead : Nat) :
    coopPoolBeatsSolo k work overhead = true ↔
      1 ≤ k ∧ k * overhead < (k - 1) * work :=
  coopPoolBeatsSolo_iff k work overhead

/-- Single-worker pools can never strictly beat solo execution. -/
theorem coopPool_single_worker_never_dominates (work overhead : Nat) :
    coopPoolBeatsSolo 1 work overhead = false :=
  coopPool_single_worker_never_beats_solo work overhead

/-- Exact break-even equality `k * overhead = (k - 1) * work` fails strict solo-dominance. -/
theorem coopPool_exact_breakeven_killed (k work overhead : Nat)
    (heq : k * overhead = (k - 1) * work) :
    coopPoolBeatsSolo k work overhead = false :=
  coopPool_breakeven_exact_fails k work overhead heq

/-- 2-Way Sybil-Split Invariance: `credit(w1) + credit(w2) <= credit(w1 + w2)`. -/
theorem coopPool_sybil_two_way_invariance (r w1 w2 d : Nat) :
    (r * w1) / d + (r * w2) / d ≤ (r * (w1 + w2)) / d :=
  sybil_split_no_credit_amplification r w1 w2 d

/-- N-Way `List.foldl` Sybil-Split Non-Amplification across arbitrary peer identity splits. -/
theorem coopPool_sybil_nway_invariance (r d : Nat) (ws : List Nat) :
    sybilSplitCredit r d ws ≤ (r * sumWeights ws) / d :=
  sybil_split_nway_foldl_no_amplification r d ws

/-- Pool Credit Conservation: aggregate Sybil-split credit never exceeds reward pool `r`. -/
theorem coopPool_sybil_pool_conservation (r d : Nat) (ws : List Nat)
    (hd : 0 < d) (hcap : sumWeights ws ≤ d) :
    sybilSplitCredit r d ws ≤ r :=
  sybil_split_pool_conservation r d ws hd hcap

/-- Deterministic Kernel-Receipt Credit Admission soundness. -/
theorem coopPool_receipt_credit_deterministic_sound (rcpt : ProofReceipt)
    (h : receiptAdmitted rcpt = true) :
    rcpt.kernelVerified = true ∧
    rcpt.axiomsClean = true ∧
    rcpt.taskDigest = rcpt.verifiedDigest ∧
    0 < receiptCredit rcpt := by
  have ⟨hk, ha, hd, _hb⟩ := receiptAdmitted_sound rcpt h
  have hpos : 0 < receiptCredit rcpt := (receiptCredit_pos_iff_admitted rcpt).mpr h
  exact ⟨hk, ha, hd, hpos⟩

/-- Advisor Non-Interference on receipt credit: untrusted advisor hints/scores have zero effect. -/
theorem coopPool_advisor_non_interference_receipt (r1 r2 : ProofReceipt)
    (hk : r1.kernelVerified = r2.kernelVerified)
    (ha : r1.axiomsClean = r2.axiomsClean)
    (ht : r1.taskDigest = r2.taskDigest)
    (hv : r1.verifiedDigest = r2.verifiedDigest)
    (hb : r1.baseCredit = r2.baseCredit) :
    receiptCredit r1 = receiptCredit r2 :=
  receiptCredit_advisor_non_interference r1 r2 hk ha ht hv hb

/-- Advisor Non-Interference on Palomar Kernel #7 `QED_LEAF` release policy. -/
theorem coopPool_advisor_non_interference_k7 (s1 s2 : Kernel7AuditState)
    (h1 : s1.phase1PreImportPassed = s2.phase1PreImportPassed)
    (h2 : s1.phase2CompiledScanned = s2.phase2CompiledScanned)
    (h3 : s1.trustCriticalViolations = s2.trustCriticalViolations)
    (h4 : s1.forbiddenAxioms = s2.forbiddenAxioms)
    (h5 : s1.missingTargets = s2.missingTargets) :
    decideQedLeafEq1 s1 = decideQedLeafEq1 s2 :=
  qedLeaf_eq1_advisor_non_interference s1 s2 h1 h2 h3 h4 h5

/-- Fail-closed unverified receipt guard: `kernelVerified = false` yields `0` minted credit. -/
theorem coopPool_receipt_unverified_zero_credit (rcpt : ProofReceipt)
    (h : rcpt.kernelVerified = false) :
    receiptCredit rcpt = 0 :=
  receiptCredit_zero_on_unverified rcpt h

/-- Fail-closed axiom-ceiling guard: `axiomsClean = false` yields `0` minted credit. -/
theorem coopPool_receipt_unclean_axioms_zero_credit (rcpt : ProofReceipt)
    (h : rcpt.axiomsClean = false) :
    receiptCredit rcpt = 0 :=
  receiptCredit_zero_on_unclean_axioms rcpt h

/-- Six-Pillar Super-Convergence Bridge lifting `ConstellationCore v4.0.0` Pillar 49 Crown. -/
theorem coopPool_six_pillar_super_convergence_bridge (b : V400SuperConvergenceBundle)
    (h : v400SuperConvergenceAdmit b = true) :
    (b.memUsed ≤ b.memCap ∧ b.hostWrites = 0 ∧ b.landlockRo = true) ∧
    (b.rcpt.kernelVerified = true ∧ b.rcpt.axiomsClean = true ∧
      b.rcpt.taskDigest = b.rcpt.verifiedDigest ∧
      receiptCredit b.rcpt = b.rcpt.baseCredit) ∧
    (1 ≤ b.workers ∧ b.workers * b.overhead < (b.workers - 1) * b.work ∧
      sybilSplitCredit b.rewardPool b.poolDenom b.sybilWeights ≤ b.rewardPool) ∧
    (0 < receiptCredit b.rcpt ∧ b.oldMastery ≤ b.newMastery) ∧
    (b.cltIntrinsic + b.cltExtraneous + b.cltGermane ≤ b.cltCap ∧ b.peekCount = 0) ∧
    (evalQedLeafGate b.k6Inputs = true ∧
      decideQedLeafEq1 b.k7State = .passed) :=
  v400_all_six_pillars_super_convergence_sound b h

/-- Super-convergence fail-closed rejection on OS host writes (`1 <= hostWrites`). -/
theorem coopPool_super_convergence_rejects_os_host_write_bridge (b : V400SuperConvergenceBundle)
    (hw : 1 ≤ b.hostWrites) :
    v400SuperConvergenceAdmit b = false :=
  v400_super_convergence_rejects_os_host_write b hw

/-- Super-convergence fail-closed rejection on unverified proof receipts (`kernelVerified = false`). -/
theorem coopPool_super_convergence_rejects_unverified_receipt_bridge (b : V400SuperConvergenceBundle)
    (hu : b.rcpt.kernelVerified = false) :
    v400SuperConvergenceAdmit b = false :=
  v400_super_convergence_rejects_unverified_receipt b hu

/-- Super-convergence fail-closed rejection on Kernel #7 Phase-1 breach or Kernel #6 smuggling. -/
theorem coopPool_super_convergence_rejects_k7_or_k6_bridge (b : V400SuperConvergenceBundle)
    (hbad : b.k7State.phase1PreImportPassed = false ∨ 1 ≤ b.k6Inputs.smuggledCount) :
    v400SuperConvergenceAdmit b = false := by
  cases hbad with
  | inl hk7 => exact v400_super_convergence_rejects_k7_init_breach b hk7
  | inr hk6 => exact v400_super_convergence_rejects_k6_smuggle b hk6

end ProofDojo.Labs.DecentCoopProofPool
