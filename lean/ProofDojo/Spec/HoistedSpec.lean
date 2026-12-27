/-
  ProofDojo.Spec.HoistedSpec — Hoisted Tier-1 Statement Definitions
  Relocates Class B Pedagogy statement definitions out of `Proofs/` into Tier-1 `Spec/`
  while preserving exact `ProofDojo.Pedagogy` namespace and downstream signatures.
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

end ProofDojo.Pedagogy
