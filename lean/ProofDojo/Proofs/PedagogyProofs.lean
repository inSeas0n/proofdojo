/-
  ProofDojo.Proofs.PedagogyProofs — Verified Prerequisite-DAG, ZPD Frontier & Mastery Kernel
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 sorryAx).
-/
import ProofDojo.Spec.SecuritySpec

namespace ProofDojo.Pedagogy

open ProofDojo.Spec

/-- Ranked curriculum node; strict rank increase on prerequisite edges prevents cycles. -/
structure LessonNode where
  id : Nat
  rank : Nat
  prereqs : List Nat
  minRetentionBps : Nat
  deriving Repr, DecidableEq

/-- Learner mastery record with FSRS-compatible per-lesson retrievability in basis points [0..10000]. -/
structure LearnerState where
  mastered : List Nat
  retentionBps : List (Nat × Nat)
  deriving Repr, DecidableEq

def lookupRetention (tbl : List (Nat × Nat)) (lid : Nat) : Nat :=
  match tbl with
  | [] => 0
  | (k, v) :: rest => if k == lid then v else lookupRetention rest lid

def prereqSatisfied (st : LearnerState) (minRet : Nat) (pid : Nat) : Bool :=
  st.mastered.contains pid && decide (lookupRetention st.retentionBps pid ≥ minRet)

def inZpdFrontier (st : LearnerState) (lesson : LessonNode) : Bool :=
  (!st.mastered.contains lesson.id) &&
  lesson.prereqs.all (prereqSatisfied st lesson.minRetentionBps)

def awardMastery (proofOk bugCaught : Bool) (retBps minRetBps : Nat) : Bool :=
  proofOk && bugCaught && decide (retBps ≥ minRetBps)

def checkDagEdgeRank (uRank vRank : Nat) : Bool :=
  decide (uRank < vRank)

/-- Soundness: awarding mastery implies Tier-1 `MasteryGateSpec`. -/
theorem awardMastery_sound (proofOk bugCaught : Bool) (retBps minRetBps : Nat)
    (h : awardMastery proofOk bugCaught retBps minRetBps = true) :
    MasteryGateSpec proofOk bugCaught retBps minRetBps := by
  unfold awardMastery at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, of_decide_eq_true h.2⟩

/-- Completeness: Tier-1 `MasteryGateSpec` guarantees mastery award succeeds. -/
theorem awardMastery_complete (proofOk bugCaught : Bool) (retBps minRetBps : Nat)
    (h : MasteryGateSpec proofOk bugCaught retBps minRetBps) :
    awardMastery proofOk bugCaught retBps minRetBps = true := by
  unfold awardMastery
  rw [h.1, h.2.1]
  simp [h.2.2]

/-- Soundness: any lesson in the ZPD frontier is strictly unmastered. -/
theorem inZpdFrontier_unmastered (st : LearnerState) (l : LessonNode)
    (h : inZpdFrontier st l = true) : st.mastered.contains l.id = false := by
  unfold inZpdFrontier at h
  rw [Bool.and_eq_true] at h
  cases hc : st.mastered.contains l.id with
  | false => rfl
  | true => rw [hc] at h; exact Bool.noConfusion h.1

/-- Structural `List.all` soundness helper (zero `Quot.sound`, zero `Classical.choice`). -/
theorem listAll_mem_true {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.all p = true → ∀ x, x ∈ xs → p x = true
  | [], _, _, hx => by cases hx
  | a :: rest, h, x, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases hx with
    | head => exact h.1
    | tail _ hmem => exact listAll_mem_true p rest h.2 x hmem

/-- Soundness: every prerequisite of a ZPD lesson is mastered above the retention floor. -/
theorem inZpdFrontier_prereqs_ok (st : LearnerState) (l : LessonNode)
    (h : inZpdFrontier st l = true) :
    ∀ p, p ∈ l.prereqs →
      st.mastered.contains p = true ∧ lookupRetention st.retentionBps p ≥ l.minRetentionBps := by
  unfold inZpdFrontier at h
  rw [Bool.and_eq_true] at h
  intro p hp
  have hall := listAll_mem_true (prereqSatisfied st l.minRetentionBps) l.prereqs h.2 p hp
  unfold prereqSatisfied at hall
  rw [Bool.and_eq_true] at hall
  exact ⟨hall.1, of_decide_eq_true hall.2⟩

/-- Transitivity of strict topological rank order forbids prerequisite 2-cycles & 3-cycles. -/
theorem dagRank_no_two_cycle (ru rv : Nat)
    (huv : checkDagEdgeRank ru rv = true) (hvu : checkDagEdgeRank rv ru = true) : False := by
  unfold checkDagEdgeRank at huv hvu
  have h1 : ru < rv := of_decide_eq_true huv
  have h2 : rv < ru := of_decide_eq_true hvu
  exact Nat.lt_irrefl ru (Nat.lt_trans h1 h2)

theorem dagRank_no_three_cycle (ru rv rw : Nat)
    (h1 : checkDagEdgeRank ru rv = true)
    (h2 : checkDagEdgeRank rv rw = true)
    (h3 : checkDagEdgeRank rw ru = true) : False := by
  unfold checkDagEdgeRank at h1 h2 h3
  have a : ru < rv := of_decide_eq_true h1
  have b : rv < rw := of_decide_eq_true h2
  have c : rw < ru := of_decide_eq_true h3
  exact Nat.lt_irrefl ru (Nat.lt_trans (Nat.lt_trans a b) c)

/-- Retention floor monotonicity: raising required retention never unlocks mastery if it failed before. -/
theorem awardMastery_floor_monotone (p b : Bool) (r m1 m2 : Nat)
    (hle : m1 ≤ m2) (h : awardMastery p b r m2 = true) :
    awardMastery p b r m1 = true := by
  have hs := awardMastery_sound p b r m2 h
  exact awardMastery_complete p b r m1 ⟨hs.1, hs.2.1, Nat.le_trans hle hs.2.2⟩

end ProofDojo.Pedagogy
