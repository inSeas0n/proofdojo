/-
  ProofDojo.Labs.DecentBftQuorumLab — Decentralized x Cryptography x Teaching Pillar:
  Byzantine Fault-Tolerant `n >= 3f + 1` Quorum Intersection (`q1 + q2 > n + f`),
  Honest-Validator Equivocation Prevention & Minimal `q = 2f` Split-Brain Counterexample.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, 0 sorryAx, <= {propext}).
-/
import ProofDojo.Spec.SecuritySpec

namespace ProofDojo.Labs.DecentBftQuorum

open ProofDojo.Spec

/-- Concrete validator participation across two competing quorums `Q1` and `Q2`. -/
structure ValidatorState where
  honest : Bool
  inQ1 : Bool
  inQ2 : Bool
  deriving Repr, DecidableEq

/-- Structural predicate counter over a concrete validator roster. -/
def countPred (p : ValidatorState → Bool) : List ValidatorState → Nat
  | [] => 0
  | v :: rest => (if p v then 1 else 0) + countPred p rest

def byzCount (vs : List ValidatorState) : Nat :=
  countPred (fun v => !v.honest) vs

def q1Count (vs : List ValidatorState) : Nat :=
  countPred (fun v => v.inQ1) vs

def q2Count (vs : List ValidatorState) : Nat :=
  countPred (fun v => v.inQ2) vs

def overlapCount (vs : List ValidatorState) : Nat :=
  countPred (fun v => v.inQ1 && v.inQ2) vs

def honestOverlapCount (vs : List ValidatorState) : Nat :=
  countPred (fun v => v.honest && v.inQ1 && v.inQ2) vs

/-- Clean BFT `n >= 3f + 1` quorum-intersection gate (`q1 + q2 > n + f`). -/
def bftQuorumSafe (n f q1 q2 : Nat) : Bool :=
  decide (3 * f + 1 ≤ n) &&
  decide (q1 ≤ n) &&
  decide (q2 ≤ n) &&
  decide (n + f < q1 + q2)

/-- Buggy sub-quorum misconception (`H5`): assumes `q1 >= 2f` and `q2 >= 2f` suffice,
    forgetting that `q = 2f` admits zero honest overlap and split-brain equivocation! -/
def buggyBftQuorumSafe (n f q1 q2 : Nat) : Bool :=
  decide (3 * f + 1 ≤ n) &&
  decide (q1 ≤ n) &&
  decide (q2 ≤ n) &&
  decide (2 * f ≤ q1) &&
  decide (2 * f ≤ q2)

/-- Minimal concrete `n = 4, f = 1, q = 2f = 2` split-brain validator roster:
    1 Byzantine equivocator in `Q1 ∩ Q2`, 1 honest in `Q1` only, 1 honest in `Q2` only, 1 partitioned. -/
def splitBrainRoster4 : List ValidatorState :=
  [⟨false, true, true⟩, ⟨true, true, false⟩, ⟨true, false, true⟩, ⟨true, false, false⟩]

/-- General parametric `n = 3f + 1, q1 = q2 = 2f` split-brain validator roster for every `f`. -/
def mkSubquorumSplitBrain (f : Nat) : List ValidatorState :=
  List.replicate f ⟨false, true, true⟩ ++
  List.replicate f ⟨true, true, false⟩ ++
  List.replicate f ⟨true, false, true⟩ ++
  [⟨true, false, false⟩]

private theorem countPred_append (p : ValidatorState → Bool) :
    ∀ (xs ys : List ValidatorState),
      countPred p (xs ++ ys) = countPred p xs + countPred p ys
  | [], ys => by simp [countPred]
  | x :: xs, ys => by
    simp only [List.cons_append, countPred, countPred_append p xs ys, Nat.add_assoc]

private theorem countPred_replicate (p : ValidatorState → Bool) (v : ValidatorState) :
    ∀ (k : Nat), countPred p (List.replicate k v) = if p v then k else 0
  | 0 => by simp [countPred]
  | k + 1 => by
    simp only [List.replicate_succ, countPred, countPred_replicate p v k]
    cases p v with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      exact Nat.add_comm 1 k

/-- Discrete inclusion-exclusion: `|Q1| + |Q2| <= |V| + |Q1 ∩ Q2|`. -/
theorem quorum_overlap_inclusion_exclusion :
    ∀ (vs : List ValidatorState),
      q1Count vs + q2Count vs ≤ vs.length + overlapCount vs
  | [] => Nat.le_refl 0
  | ⟨h, q1, q2⟩ :: rest => by
    have ih := quorum_overlap_inclusion_exclusion rest
    unfold q1Count q2Count overlapCount at ih ⊢
    simp only [countPred, List.length_cons]
    cases q1 <;> cases q2 <;> simp only [Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true]
    · -- false, false
      simp only [Nat.zero_add]
      exact Nat.le_trans ih (Nat.add_le_add_right (Nat.le_succ _) _)
    · -- false, true
      simp only [Nat.zero_add]
      have h1 : countPred (fun v => v.inQ1) rest + (1 + countPred (fun v => v.inQ2) rest)
          = (countPred (fun v => v.inQ1) rest + countPred (fun v => v.inQ2) rest) + 1 := by
        rw [Nat.add_comm 1, ← Nat.add_assoc]
      have h2 : (rest.length + 1) + countPred (fun v => v.inQ1 && v.inQ2) rest
          = (rest.length + countPred (fun v => v.inQ1 && v.inQ2) rest) + 1 := by
        rw [Nat.add_right_comm]
      rw [h1, h2]
      exact Nat.add_le_add_right ih 1
    · -- true, false
      simp only [Nat.zero_add]
      have h1 : (1 + countPred (fun v => v.inQ1) rest) + countPred (fun v => v.inQ2) rest
          = (countPred (fun v => v.inQ1) rest + countPred (fun v => v.inQ2) rest) + 1 := by
        rw [Nat.add_assoc, Nat.add_comm 1]
      have h2 : (rest.length + 1) + countPred (fun v => v.inQ1 && v.inQ2) rest
          = (rest.length + countPred (fun v => v.inQ1 && v.inQ2) rest) + 1 := by
        rw [Nat.add_right_comm]
      rw [h1, h2]
      exact Nat.add_le_add_right ih 1
    · -- true, true
      have h1 : (1 + countPred (fun v => v.inQ1) rest) + (1 + countPred (fun v => v.inQ2) rest)
          = (countPred (fun v => v.inQ1) rest + countPred (fun v => v.inQ2) rest) + 2 := by
        rw [Nat.add_assoc, Nat.add_left_comm (countPred (fun v => v.inQ1) rest) 1,
            ← Nat.add_assoc 1 1, Nat.add_comm 2]
      have h2 : (rest.length + 1) + (1 + countPred (fun v => v.inQ1 && v.inQ2) rest)
          = (rest.length + countPred (fun v => v.inQ1 && v.inQ2) rest) + 2 := by
        rw [Nat.add_assoc, ← Nat.add_assoc 1 1, Nat.add_comm (1 + 1), ← Nat.add_assoc]
      rw [h1, h2]
      exact Nat.add_le_add_right ih 2

/-- Every node in `Q1 ∩ Q2` is either Byzantine or an honest intersection node. -/
theorem overlap_le_byz_add_honest_overlap :
    ∀ (vs : List ValidatorState),
      overlapCount vs ≤ byzCount vs + honestOverlapCount vs
  | [] => Nat.le_refl 0
  | ⟨h, q1, q2⟩ :: rest => by
    have ih := overlap_le_byz_add_honest_overlap rest
    unfold overlapCount byzCount honestOverlapCount at ih ⊢
    simp only [countPred]
    cases h <;> cases q1 <;> cases q2 <;>
      simp only [Bool.not_false, Bool.not_true,
                 Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
    · rw [Nat.add_assoc]; exact Nat.le_trans ih (Nat.le_add_left _ 1)
    · rw [Nat.add_assoc]; exact Nat.le_trans ih (Nat.le_add_left _ 1)
    · rw [Nat.add_assoc]; exact Nat.le_trans ih (Nat.le_add_left _ 1)
    · rw [Nat.add_assoc]
      exact Nat.add_le_add_left ih 1
    · exact ih
    · exact ih
    · exact ih
    · rw [Nat.add_left_comm]
      exact Nat.add_le_add_left ih 1

/-- Any positive predicate count yields a concrete witness validator in the roster. -/
theorem countPred_pos_implies_exists (p : ValidatorState → Bool) :
    ∀ (vs : List ValidatorState),
      1 ≤ countPred p vs → ∃ v, v ∈ vs ∧ p v = true
  | [], h => by cases h
  | v :: rest, h => by
    unfold countPred at h
    cases hp : p v with
    | true =>
      exact ⟨v, List.Mem.head rest, hp⟩
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      obtain ⟨w, hmem, hpw⟩ := countPred_pos_implies_exists p rest h
      exact ⟨w, List.Mem.tail v hmem, hpw⟩

/-- BFT Quorum Intersection (Pigeonhole): `byzCount <= f` and `q1 + q2 > n + f`
    guarantee at least one honest validator in `Q1 ∩ Q2`. -/
theorem bft_honest_overlap_pos (vs : List ValidatorState) (f : Nat)
    (hbyz : byzCount vs ≤ f)
    (hq : vs.length + f < q1Count vs + q2Count vs) :
    1 ≤ honestOverlapCount vs := by
  have hinc := quorum_overlap_inclusion_exclusion vs
  have hpart := overlap_le_byz_add_honest_overlap vs
  have h1 : vs.length + f < vs.length + overlapCount vs := Nat.lt_of_lt_of_le hq hinc
  have h2 : f < overlapCount vs := Nat.lt_of_add_lt_add_left h1
  have h3 : f < byzCount vs + honestOverlapCount vs := Nat.lt_of_lt_of_le h2 hpart
  have h4 : byzCount vs < byzCount vs + honestOverlapCount vs := Nat.lt_of_le_of_lt hbyz h3
  have h5 : 0 < honestOverlapCount vs := by
    have h4' : byzCount vs + 0 < byzCount vs + honestOverlapCount vs := by
      simpa [Nat.add_zero] using h4
    exact Nat.lt_of_add_lt_add_left h4'
  exact h5

/-- Constructive existence of an honest validator present in both quorums `Q1` and `Q2`. -/
theorem bft_exists_honest_intersection (vs : List ValidatorState) (f : Nat)
    (hbyz : byzCount vs ≤ f)
    (hq : vs.length + f < q1Count vs + q2Count vs) :
    ∃ v, v ∈ vs ∧ v.honest = true ∧ v.inQ1 = true ∧ v.inQ2 = true := by
  have hpos := bft_honest_overlap_pos vs f hbyz hq
  obtain ⟨v, hmem, hpred⟩ := countPred_pos_implies_exists (fun x => x.honest && x.inQ1 && x.inQ2) vs hpos
  simp only [Bool.and_eq_true] at hpred
  exact ⟨v, hmem, hpred.1.1, hpred.1.2, hpred.2⟩

/-- Equivocation / Split-Brain Safety: honest overlap forces any two quorum-certified blocks
    `b1, b2` to agree (`b1 = b2`). -/
theorem bft_no_equivocation (vs : List ValidatorState) (f b1 b2 : Nat)
    (hbyz : byzCount vs ≤ f)
    (hq : vs.length + f < q1Count vs + q2Count vs)
    (hhonest : ∀ v, v ∈ vs → v.honest = true → v.inQ1 = true → v.inQ2 = true → b1 = b2) :
    b1 = b2 := by
  obtain ⟨v, hmem, hh, hq1, hq2⟩ := bft_exists_honest_intersection vs f hbyz hq
  exact hhonest v hmem hh hq1 hq2

/-- Classic BFT quorum sizing (`n >= 3f + 1`, `q1, q2 >= n - f`) always satisfies `bftQuorumSafe`. -/
theorem bft_classic_quorum_safe (n f q1 q2 : Nat)
    (hn : 3 * f + 1 ≤ n)
    (hq1 : n - f ≤ q1) (hq2 : n - f ≤ q2)
    (h1n : q1 ≤ n) (h2n : q2 ≤ n) :
    bftQuorumSafe n f q1 q2 = true := by
  unfold bftQuorumSafe
  have hf_le_n : f ≤ n := by
    have h1 : f ≤ 3 * f := by
      have : 1 * f ≤ 3 * f := Nat.mul_le_mul_right f (by decide : 1 ≤ 3)
      simpa [Nat.one_mul] using this
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_succ (3 * f)) hn)
  have hsum_ge : (n - f) + (n - f) ≤ q1 + q2 := Nat.add_le_add hq1 hq2
  have hadd_cancel : (n - f) + f = n := Nat.sub_add_cancel hf_le_n
  have hnf_gt : n + f < (n - f) + (n - f) := by
    have h3f_lt : f + f + f < n := by
      have h3 : 3 * f = f + f + f := by
        rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
      rw [← h3]
      exact hn
    have hstep1 : (n + f) + (f + f) < ((n - f) + (n - f)) + (f + f) := by
      have hlhs : (n + f) + (f + f) = n + (f + f + f) := by
        rw [Nat.add_assoc, ← Nat.add_assoc f f f]
      have hrhs : ((n - f) + (n - f)) + (f + f) = n + n := by
        calc
          ((n - f) + (n - f)) + (f + f)
              = ((n - f) + f) + ((n - f) + f) := by
                rw [Nat.add_assoc, Nat.add_left_comm (n - f) f, ← Nat.add_assoc]
          _ = n + n := by rw [hadd_cancel]
      rw [hlhs, hrhs]
      exact Nat.add_lt_add_left h3f_lt n
    exact Nat.lt_of_add_lt_add_right hstep1
  have hstrict : n + f < q1 + q2 := Nat.lt_of_lt_of_le hnf_gt hsum_ge
  simp [hn, h1n, h2n, hstrict]

/-- Soundness: passing `bftQuorumSafe` implies Tier-1 `BftQuorumIntersectionSpec`. -/
theorem bftQuorumSafe_sound (n f q1 q2 : Nat)
    (h : bftQuorumSafe n f q1 q2 = true) :
    BftQuorumIntersectionSpec n f q1 q2 := by
  unfold bftQuorumSafe at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hn, h1⟩, h2⟩, hsum⟩ := h
  exact ⟨of_decide_eq_true hn, of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true hsum⟩

/-- Exact minimal `n = 4, f = 1, q = 2f = 2` split-brain counterexample:
    zero honest overlap despite `buggyBftQuorumSafe = true`, while clean `bftQuorumSafe = false`. -/
theorem bft_subquorum_2f_splitbrain_minimal :
    splitBrainRoster4.length = 4 ∧
    byzCount splitBrainRoster4 = 1 ∧
    q1Count splitBrainRoster4 = 2 ∧
    q2Count splitBrainRoster4 = 2 ∧
    honestOverlapCount splitBrainRoster4 = 0 ∧
    buggyBftQuorumSafe 4 1 2 2 = true ∧
    bftQuorumSafe 4 1 2 2 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Parametric `q = 2f` split-brain construction for every `f`: `n = 3f + 1`, `byz = f`,
    `|Q1| = |Q2| = 2f`, and strictly `0` honest validators in `Q1 ∩ Q2`. -/
theorem bft_subquorum_2f_splitbrain_parametric (f : Nat) :
    (mkSubquorumSplitBrain f).length = 3 * f + 1 ∧
    byzCount (mkSubquorumSplitBrain f) = f ∧
    q1Count (mkSubquorumSplitBrain f) = 2 * f ∧
    q2Count (mkSubquorumSplitBrain f) = 2 * f ∧
    honestOverlapCount (mkSubquorumSplitBrain f) = 0 := by
  unfold mkSubquorumSplitBrain byzCount q1Count q2Count honestOverlapCount
  have h3f : f + f + f = 3 * f := by
    rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
  have h2f : f + f = 2 * f := by
    rw [Nat.succ_mul, Nat.one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, List.length_singleton]
    rw [h3f]
  · simp [countPred_append, countPred_replicate, countPred]
  · simp [countPred_append, countPred_replicate, countPred, h2f]
  · simp [countPred_append, countPred_replicate, countPred, h2f]
  · simp [countPred_append, countPred_replicate, countPred]

/-- Formal disproof of the sub-quorum `q = 2f` misconception (`buggyBftQuorumSafe` fails safety). -/
theorem bft_subquorum_buggy_disproof :
    ¬ (∀ (n f q1 q2 : Nat) (vs : List ValidatorState),
        buggyBftQuorumSafe n f q1 q2 = true →
        vs.length = n →
        byzCount vs ≤ f →
        q1Count vs = q1 →
        q2Count vs = q2 →
        1 ≤ honestOverlapCount vs) := by
  intro hall
  have hpos := hall 4 1 2 2 splitBrainRoster4 rfl rfl (Nat.le_refl 1) rfl rfl
  cases hpos

end ProofDojo.Labs.DecentBftQuorum
