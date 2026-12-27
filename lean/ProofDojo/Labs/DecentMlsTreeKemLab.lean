/-
  ProofDojo.Labs.DecentMlsTreeKemLab — Decentralized x Cryptography Pillar: RFC 9420 MLS TreeKEM
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 sorryAx).
-/
import ProofDojo.Spec.SecuritySpec

namespace ProofDojo.Labs.DecentMls

open ProofDojo.Spec

/-- Left-balanced binary ratchet-tree node count (RFC 9420 Sec. 7.1): `2 * n - 1` for `n >= 1`. -/
def ratchetTreeNodes (nLeaves : Nat) : Nat :=
  if nLeaves == 0 then 0 else 2 * nLeaves - 1

/-- MLS TreeKEM commit transition descriptor. -/
structure MlsCommit where
  epochBefore : Nat
  epochAfter : Nat
  nLeaves : Nat
  targetNodeIdx : Nat
  parentHashValid : Bool
  oldEpochZeroized : Bool
  freshLeafEntropy : Bool
  singleCommitWinner : Bool
  deriving Repr, DecidableEq

/-- Clean RFC 9420 MLS UpdatePath commit validator. -/
def mlsCommitSafe (c : MlsCommit) : Bool :=
  decide (1 ≤ c.nLeaves) &&
  decide (c.targetNodeIdx < ratchetTreeNodes c.nLeaves) &&
  decide (c.epochAfter = c.epochBefore + 1) &&
  c.parentHashValid &&
  c.oldEpochZeroized &&
  c.freshLeafEntropy &&
  c.singleCommitWinner

/-- Helper: for `n >= 1`, `ratchetTreeNodes n = 2 * n - 1`. -/
theorem ratchetTreeNodes_pos (n : Nat) (hn : 1 ≤ n) :
    ratchetTreeNodes n = 2 * n - 1 := by
  unfold ratchetTreeNodes
  have hne : (n == 0) = false := by
    cases n with
    | zero => cases hn
    | succ _ => rfl
  simp [hne]

/-- Soundness: passing `mlsCommitSafe` implies Tier-1 `MlsCommitSafe` (FS + PCS + parent-hash + epoch+1). -/
theorem mlsCommitSafe_sound (c : MlsCommit) (h : mlsCommitSafe c = true) :
    MlsCommitSafe c.epochBefore c.epochAfter c.nLeaves c.targetNodeIdx
      c.parentHashValid c.oldEpochZeroized c.freshLeafEntropy c.singleCommitWinner := by
  unfold mlsCommitSafe at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hidx⟩, hepoch⟩, hph⟩, hold⟩, hfresh⟩, hsingle⟩ := h
  have hn' : 1 ≤ c.nLeaves := of_decide_eq_true hn
  have hidx' : c.targetNodeIdx < ratchetTreeNodes c.nLeaves := of_decide_eq_true hidx
  rw [ratchetTreeNodes_pos c.nLeaves hn'] at hidx'
  exact ⟨hn', hidx', of_decide_eq_true hepoch, hph, hold, hfresh, hsingle⟩

/-- Strict epoch monotonicity: verified MLS commits never regress or stall an epoch. -/
theorem mlsCommitSafe_epoch_strict_gt (c : MlsCommit) (h : mlsCommitSafe c = true) :
    c.epochBefore < c.epochAfter := by
  have hs := mlsCommitSafe_sound c h
  rw [hs.2.2.1]
  exact Nat.lt_succ_self c.epochBefore

end ProofDojo.Labs.DecentMls
