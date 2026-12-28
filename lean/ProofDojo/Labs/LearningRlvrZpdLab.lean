/-
  ProofDojo.Labs.LearningRlvrZpdLab — Lab 9 (Learning x Teaching Pillar, VeriEpoch):
  Anytime-Valid `e`-Process RLVR Ville Optional-Stopping Immunity & Unkilled-Mutant `e = 0` Veto
  + Q-Matrix Prerequisite-DAG Diagnostic Blame Localization & Rasch-Monotone ZPD Band.
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}.
  Palomar Kernel #6 Isolation: ZERO `def`/`structure` in this file; all statement definitions
  reside strictly in Tier-1 `ProofDojo.Spec.{SecuritySpec,HoistedSpec}`.
-/
import ProofDojo.Spec.SecuritySpec
import ProofDojo.Spec.HoistedSpec

namespace ProofDojo.Labs.LearningRlvrZpd

open ProofDojo.Spec

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem bool_and_false_right : ∀ (a : Bool), (a && false) = false
  | true => rfl
  | false => rfl

private theorem nat_beq_false_of_pos : ∀ (n : Nat), 0 < n → Nat.beq n 0 = false
  | 0, h => nomatch h
  | _ + 1, _ => rfl

private theorem nat_ble_false_of_gt (a b : Nat) (h : b < a) : Nat.ble a b = false := by
  cases hle : Nat.ble a b with
  | false => rfl
  | true =>
    exfalso
    exact Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hle) h

/-- Anti-Reward-Hacking Veto: an unkilled BugInjection mutant (`mutantKilled = false`)
    clamps effective `e`-value to `0`, wipes wealth to `0`, and blocks promotion. -/
theorem rlvr_unkilled_mutant_forces_zero_wealth (l : RlvrEProcessState)
    (h : l.mutantKilled = false) :
    effectiveEValue l = 0 ∧ rlvrWealthNext l = 0 ∧ rlvrEProcessAdmit l = false := by
  have heff : effectiveEValue l = 0 := by
    unfold effectiveEValue
    rw [h, bool_and_false_right]
    rfl
  have hwn : rlvrWealthNext l = 0 := by
    unfold rlvrWealthNext
    rw [heff, Nat.mul_zero, Nat.zero_div]
  have hadm : rlvrEProcessAdmit l = false := by
    unfold rlvrEProcessAdmit
    rw [h, bool_and_false_right]
    rfl
  exact ⟨heff, hwn, hadm⟩

/-- Compromised Kernel #6 integrity (`kernel6Clean = false`) clamps `e`-value and wealth to `0`. -/
theorem rlvr_unclean_kernel6_forces_zero_wealth (l : RlvrEProcessState)
    (h : l.kernel6Clean = false) :
    effectiveEValue l = 0 ∧ rlvrWealthNext l = 0 ∧ rlvrEProcessAdmit l = false := by
  have heff : effectiveEValue l = 0 := by
    unfold effectiveEValue
    rw [h, bool_and_false_right]
    rfl
  have hwn : rlvrWealthNext l = 0 := by
    unfold rlvrWealthNext
    rw [heff, Nat.mul_zero, Nat.zero_div]
  have hadm : rlvrEProcessAdmit l = false := by
    unfold rlvrEProcessAdmit
    rw [h, bool_and_false_right]
    rfl
  exact ⟨heff, hwn, hadm⟩

/-- Under any null/regressing RLVR step (`wealthPrev <= scale`, `rawEValue <= scale`),
    exact integer floor wealth stays bounded by `<= scale` (non-increasing supermartingale). -/
theorem rlvr_null_supermartingale_bounded_by_scale (l : RlvrEProcessState)
    (hScale : 0 < l.scale) (hW : l.wealthPrev ≤ l.scale) (hE : l.rawEValue ≤ l.scale) :
    rlvrWealthNext l ≤ l.scale := by
  unfold rlvrWealthNext
  have hEffLe : effectiveEValue l ≤ l.scale := by
    unfold effectiveEValue
    cases (l.verifierBacked && l.mutantKilled && l.kernel6Clean) with
    | false => exact Nat.zero_le l.scale
    | true => exact hE
  have hProd : l.wealthPrev * effectiveEValue l ≤ l.scale * l.scale :=
    Nat.mul_le_mul hW hEffLe
  have hDiv : (l.wealthPrev * effectiveEValue l) / l.scale ≤ (l.scale * l.scale) / l.scale :=
    Nat.div_le_div_right hProd
  rw [Nat.mul_div_cancel l.scale hScale] at hDiv
  exact hDiv

/-- Ville Optional-Stopping Immunity: a null/regressing RLVR checkpoint
    (`wealthPrev <= scale`, `rawEValue <= scale`) can NEVER cross the promotion threshold
    `scale * invAlpha` (`invAlpha >= 20`) at any stopping time. -/
theorem rlvr_null_supermartingale_never_promotes (l : RlvrEProcessState)
    (hW : l.wealthPrev ≤ l.scale) (hE : l.rawEValue ≤ l.scale) :
    rlvrEProcessAdmit l = false := by
  cases hadm : rlvrEProcessAdmit l with
  | false => rfl
  | true =>
    exfalso
    unfold rlvrEProcessAdmit at hadm
    have ⟨h1, hThresh⟩ := bool_and_elim hadm
    have ⟨h2, hInv⟩ := bool_and_elim h1
    have ⟨_, hScaleB⟩ := bool_and_elim h2
    have hScalePos : 0 < l.scale := Nat.le_of_ble_eq_true hScaleB
    have hInv20 : 20 ≤ l.invAlpha := Nat.le_of_ble_eq_true hInv
    have hGe : l.scale * l.invAlpha ≤ rlvrWealthNext l := Nat.le_of_ble_eq_true hThresh
    have hLe : rlvrWealthNext l ≤ l.scale :=
      rlvr_null_supermartingale_bounded_by_scale l hScalePos hW hE
    have h20S : l.scale * 20 ≤ l.scale * l.invAlpha := Nat.mul_le_mul_left l.scale hInv20
    have hContra : l.scale * 20 ≤ l.scale := Nat.le_trans h20S (Nat.le_trans hGe hLe)
    have hStrict : l.scale < l.scale * 20 := by
      have h1lt20 : 1 < 20 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true rfl)
      have hMul := Nat.mul_lt_mul_of_pos_left h1lt20 hScalePos
      rw [Nat.mul_one] at hMul
      exact hMul
    exact Nat.not_lt_of_ge hContra hStrict

/-- Passing `rlvrEProcessAdmit` implies Tier-1 `RlvrEProcessSpec`. -/
theorem rlvr_admit_implies_verified_threshold (l : RlvrEProcessState)
    (h : rlvrEProcessAdmit l = true) :
    RlvrEProcessSpec l.verifierBacked l.mutantKilled l.kernel6Clean l.scale l.invAlpha (rlvrWealthNext l) := by
  unfold rlvrEProcessAdmit at h
  have ⟨h1, hTh⟩ := bool_and_elim h
  have ⟨h2, hInv⟩ := bool_and_elim h1
  have ⟨h3, hSc⟩ := bool_and_elim h2
  have ⟨h4, hK6⟩ := bool_and_elim h3
  have ⟨hVer, hMut⟩ := bool_and_elim h4
  exact ⟨hVer, hMut, hK6, Nat.le_of_ble_eq_true hSc, Nat.le_of_ble_eq_true hInv, Nat.le_of_ble_eq_true hTh⟩

/-- Passing `teachingZpdAdmit` implies Tier-1 `TeachingZpdSpec`. -/
theorem teaching_admit_implies_prereq_and_zpd (t : TeachingZpdState)
    (h : teachingZpdAdmit t = true) :
    TeachingZpdSpec t.dagAcyclic (missingPrereqMask t) t.learnerTheta t.itemDifficulty t.zpdHalfWidth
      t.mutantRepaired t.answerNotLeaked := by
  unfold teachingZpdAdmit at h
  have ⟨h1, hNoLeak⟩ := bool_and_elim h
  have ⟨h2, hRep⟩ := bool_and_elim h1
  have ⟨h3, hHi⟩ := bool_and_elim h2
  have ⟨h4, hLo⟩ := bool_and_elim h3
  have ⟨hDag, hMiss⟩ := bool_and_elim h4
  exact ⟨hDag, Nat.eq_of_beq_eq_true hMiss, Nat.le_of_ble_eq_true hLo,
         Nat.le_of_ble_eq_true hHi, hRep, hNoLeak⟩

/-- Diagnostic Blame Localization: whenever any prerequisite bit is missing (`missingPrereqMask t > 0`),
    `teachingZpdAdmit` unconditionally rejects admission. -/
theorem teaching_diagnostic_blame_blocks_admit (t : TeachingZpdState)
    (h : 0 < missingPrereqMask t) : teachingZpdAdmit t = false := by
  unfold teachingZpdAdmit
  rw [nat_beq_false_of_pos (missingPrereqMask t) h, bool_and_false_right]
  rfl

/-- Socratic anti-leak violation (`answerNotLeaked = false`) is unconditionally rejected. -/
theorem teaching_rejects_answer_leak (t : TeachingZpdState)
    (h : t.answerNotLeaked = false) : teachingZpdAdmit t = false := by
  unfold teachingZpdAdmit
  rw [h, bool_and_false_right]

/-- Rasch/IRT Logit Monotonicity: higher learner ability (`theta1 <= theta2`) and lower item difficulty
    (`d2 <= d1`) monotonically increase the exact Rasch success margin. -/
theorem teaching_rasch_margin_monotone (theta1 theta2 d1 d2 : Nat)
    (hTheta : theta1 ≤ theta2) (hDiff : d2 ≤ d1) :
    theta1 + d2 ≤ theta2 + d1 :=
  Nat.add_le_add hTheta hDiff

/-- Items strictly harder than the learner's upper ZPD band (`theta + hw < diff`) are rejected. -/
theorem teaching_rejects_out_of_zpd_hard (t : TeachingZpdState)
    (h : t.learnerTheta + t.zpdHalfWidth < t.itemDifficulty) : teachingZpdAdmit t = false := by
  unfold teachingZpdAdmit
  rw [nat_ble_false_of_gt t.itemDifficulty (t.learnerTheta + t.zpdHalfWidth) h, bool_and_false_right]
  rfl

/-- Compositional Lab 9 theorem: passing `rlvrZpdMasteryAdmit` guarantees BOTH Tier-1 `RlvrEProcessSpec`
    and Tier-1 `TeachingZpdSpec` simultaneously. -/
theorem rlvrZpd_mastery_admit_sound (l : RlvrEProcessState) (t : TeachingZpdState)
    (h : rlvrZpdMasteryAdmit l t = true) :
    RlvrEProcessSpec l.verifierBacked l.mutantKilled l.kernel6Clean l.scale l.invAlpha (rlvrWealthNext l) ∧
    TeachingZpdSpec t.dagAcyclic (missingPrereqMask t) t.learnerTheta t.itemDifficulty t.zpdHalfWidth
      t.mutantRepaired t.answerNotLeaked := by
  unfold rlvrZpdMasteryAdmit at h
  have ⟨hl, ht⟩ := bool_and_elim h
  exact ⟨rlvr_admit_implies_verified_threshold l hl, teaching_admit_implies_prereq_and_zpd t ht⟩

end ProofDojo.Labs.LearningRlvrZpd
