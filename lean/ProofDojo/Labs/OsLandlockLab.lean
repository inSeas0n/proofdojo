/-
  ProofDojo.Labs.OsLandlockLab — OS Pillar: Linux Landlock LSM Hierarchical Capability Sandbox
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, 0 sorryAx, <= {propext}).
-/
import ProofDojo.Spec.SecuritySpec

namespace ProofDojo.Labs.OsLandlock

open ProofDojo.Spec

/-- Structural 16-bit bitwise AND over low `fuel` bits (bit-exact with C/Python `&`, 0 Choice). -/
def bitAndAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
    let r := bitAndAux k (capDiv2 a) (capDiv2 b)
    if capMod2 a && capMod2 b then 1 + 2 * r else 2 * r

/-- Structural 16-bit bitwise OR over low `fuel` bits (used in BugInjection H1, 0 Choice). -/
def bitOrAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
    let r := bitOrAux k (capDiv2 a) (capDiv2 b)
    if capMod2 a || capMod2 b then 1 + 2 * r else 2 * r

def capBitAnd (a b : Nat) : Nat := bitAndAux 16 a b
def capBitOr (a b : Nat) : Nat := bitOrAux 16 a b

/-- Landlock `landlock_restrict_self`: hierarchical intersection of parent and new ruleset masks. -/
def restrictSelf (parent rule : Nat) : Nat :=
  capBitAnd parent rule

/-- Stacking an arbitrary chain of Landlock domains (`fork`/`exec` inheritance). -/
def applyRules : Nat → List Nat → Nat
  | parent, [] => parent
  | parent, r :: rs => applyRules (restrictSelf parent r) rs

/-- Bitmask subset predicate: every bit set in `sub` is also set in `sup`. -/
def maskSubset (sub sup : Nat) : Bool :=
  decide (capBitAnd sub sup = sub)

/-- ABI unknown-bit fail-closed sanitizer: strips any access bit beyond kernel-known ABI. -/
def abiMaskSanitize (requested knownAbi : Nat) : Nat :=
  capBitAnd requested knownAbi

/-- Cross-mount / cross-directory `rename` confinement check. -/
def renameAllowed (srcDomain dstDomain : Nat) : Bool :=
  maskSubset dstDomain srcDomain

/-- Combined executable Landlock transition validator (Clean model). -/
def landlockTransitionSafe (parent rule knownAbi dstDomain : Nat) : Bool :=
  let effRule := abiMaskSanitize rule knownAbi
  let child := restrictSelf parent effRule
  maskSubset child parent && maskSubset effRule knownAbi && renameAllowed child dstDomain

private theorem capDiv2_two_mul : ∀ r : Nat, capDiv2 (2 * r) = r
  | 0 => rfl
  | r + 1 => congrArg Nat.succ (capDiv2_two_mul r)

private theorem capDiv2_one_add_two_mul : ∀ r : Nat, capDiv2 (1 + 2 * r) = r
  | 0 => rfl
  | r + 1 => congrArg Nat.succ (capDiv2_one_add_two_mul r)

private theorem capMod2_two_mul : ∀ r : Nat, capMod2 (2 * r) = false
  | 0 => rfl
  | r + 1 => capMod2_two_mul r

private theorem capMod2_one_add_two_mul : ∀ r : Nat, capMod2 (1 + 2 * r) = true
  | 0 => rfl
  | r + 1 => capMod2_one_add_two_mul r

private theorem capHasBit_zero : ∀ i : Nat, capHasBit 0 i = false
  | 0 => rfl
  | i + 1 => capHasBit_zero i

private theorem bitAndAux_bit_sound :
    ∀ (k a b i : Nat),
      capHasBit (bitAndAux k a b) i = true →
      capHasBit a i = true ∧ capHasBit b i = true
  | 0, _, _, i, h => by
    unfold bitAndAux at h
    rw [capHasBit_zero] at h
    exact Bool.noConfusion h
  | k + 1, a, b, 0, h => by
    unfold bitAndAux capHasBit at h
    unfold capHasBit
    cases ha : capMod2 a with
    | false =>
      simp only [ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      rw [capMod2_two_mul] at h
      exact Bool.noConfusion h
    | true =>
      cases hb : capMod2 b with
      | false =>
        simp only [ha, hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
        rw [capMod2_two_mul] at h
        exact Bool.noConfusion h
      | true =>
        exact ⟨rfl, rfl⟩
  | k + 1, a, b, j + 1, h => by
    unfold bitAndAux capHasBit at h
    unfold capHasBit
    cases hab : (capMod2 a && capMod2 b) with
    | false =>
      simp only [hab, Bool.false_eq_true, ↓reduceIte] at h
      rw [capDiv2_two_mul] at h
      exact bitAndAux_bit_sound k (capDiv2 a) (capDiv2 b) j h
    | true =>
      simp only [hab, ↓reduceIte] at h
      rw [capDiv2_one_add_two_mul] at h
      exact bitAndAux_bit_sound k (capDiv2 a) (capDiv2 b) j h

/-- Soundness: `maskSubset sub sup = true` implies bitwise containment (zero `Classical.choice`). -/
theorem maskSubset_sound (sub sup : Nat) (hsub : maskSubset sub sup = true) :
    LandlockNoEscalation sup sub := by
  intro i hb
  unfold maskSubset at hsub
  have heq : capBitAnd sub sup = sub := of_decide_eq_true hsub
  have h2 : capHasBit (capBitAnd sub sup) i = true := by rw [heq]; exact hb
  unfold capBitAnd at h2
  exact (bitAndAux_bit_sound 16 sub sup i h2).2

/-- Soundness: `restrictSelf` satisfies Tier-1 `LandlockNoEscalation`. -/
theorem restrictSelf_no_escalation (parent rule : Nat) :
    LandlockNoEscalation parent (restrictSelf parent rule) := by
  intro i h
  unfold restrictSelf capBitAnd at h
  exact (bitAndAux_bit_sound 16 parent rule i h).1

/-- Soundness: stacking arbitrary chains of Landlock rulesets never escalates privileges. -/
theorem applyRules_no_escalation (rules : List Nat) :
    ∀ parent : Nat, LandlockNoEscalation parent (applyRules parent rules) := by
  induction rules with
  | nil =>
    intro parent i h
    exact h
  | cons r rs ih =>
    intro parent i h
    unfold applyRules at h
    have h1 : capHasBit (restrictSelf parent r) i = true := ih (restrictSelf parent r) i h
    exact restrictSelf_no_escalation parent r i h1

/-- Soundness: unknown future ABI bits are stripped fail-closed. -/
theorem abiMaskSanitize_bounded (req knownAbi : Nat) :
    LandlockNoEscalation knownAbi (abiMaskSanitize req knownAbi) := by
  intro i h
  unfold abiMaskSanitize capBitAnd at h
  exact (bitAndAux_bit_sound 16 req knownAbi i h).2

/-- Soundness: `renameAllowed` guarantees target access never exceeds source domain. -/
theorem renameAllowed_no_escalation (src dst : Nat) (h : renameAllowed src dst = true) :
    LandlockNoEscalation src dst :=
  maskSubset_sound dst src h

/-- Compositional theorem: passing `landlockTransitionSafe` guarantees zero escalation across all layers. -/
theorem landlockTransitionSafe_sound (parent rule knownAbi dstDomain : Nat)
    (h : landlockTransitionSafe parent rule knownAbi dstDomain = true) :
    LandlockNoEscalation parent (restrictSelf parent (abiMaskSanitize rule knownAbi)) ∧
    LandlockNoEscalation knownAbi (abiMaskSanitize rule knownAbi) ∧
    LandlockNoEscalation (restrictSelf parent (abiMaskSanitize rule knownAbi)) dstDomain := by
  unfold landlockTransitionSafe at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨
    restrictSelf_no_escalation parent (abiMaskSanitize rule knownAbi),
    abiMaskSanitize_bounded rule knownAbi,
    renameAllowed_no_escalation _ dstDomain h.2
  ⟩

end ProofDojo.Labs.OsLandlock
