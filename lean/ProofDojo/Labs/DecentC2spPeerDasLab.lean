/-
  ProofDojo.Labs.DecentC2spPeerDasLab — Lab 8 (Crypto x Decentralized Pillar, VeriEpoch):
  C2SP Witness-Cosigned Transparency Log (Anti-Split-View Pigeonhole + RFC 6962 0x00/0x01
  Domain Separation + Append-Only Growth) & EIP-7594 PeerDAS Exact Integer Column Sampling.
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}.
  Palomar Kernel #6 Isolation: ZERO `def`/`structure` in this file; all statement definitions
  reside strictly in Tier-1 `ProofDojo.Spec.{SecuritySpec,HoistedSpec}`.
-/
import ProofDojo.Spec.SecuritySpec
import ProofDojo.Spec.HoistedSpec

namespace ProofDojo.Labs.DecentC2spPeerDas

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

private theorem nat_ble_false_of_gt (a b : Nat) (h : b < a) : Nat.ble a b = false := by
  cases hle : Nat.ble a b with
  | false => rfl
  | true =>
    exfalso
    exact Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hle) h

private theorem nat_blt_false_of_ge (a b : Nat) (h : b ≤ a) : Nat.blt a b = false := by
  cases hlt : Nat.blt a b with
  | false => rfl
  | true =>
    exfalso
    exact Nat.not_lt_of_ge h (Nat.le_of_ble_eq_true hlt)

/-- Exact integer `pow2Nat n` is strictly positive for all `n`. -/
theorem pow2Nat_pos : ∀ (n : Nat), 0 < pow2Nat n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    have ih := pow2Nat_pos n
    change 0 < 2 * pow2Nat n
    rw [Nat.two_mul]
    exact Nat.add_pos_left ih (pow2Nat n)

/-- Exact integer `pow2Nat` is monotonically non-decreasing (`m <= n -> 2^m <= 2^n`). -/
theorem pow2Nat_mono {m n : Nat} (h : m ≤ n) : pow2Nat m ≤ pow2Nat n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    change pow2Nat m ≤ 2 * pow2Nat k
    rw [Nat.two_mul]
    exact Nat.le_trans ih (Nat.le_add_right (pow2Nat k) (pow2Nat k))

/-- Anti-Split-View Witness Quorum Intersection Pigeonhole: if `n + f < 2 * t`, then any two
    witness quorums `w1 >= t` and `w2 >= t` from a pool of `<= n` witnesses overlap in strictly
    more than `f` witnesses (`f < quorumOverlap w1 w2 u`), forcing an honest witness in both. -/
theorem c2sp_quorum_intersection_honest_witness (n f t w1 w2 u : Nat)
    (hQuorum : n + f < 2 * t) (hw1 : t ≤ w1) (hw2 : t ≤ w2) (hu : u ≤ n) :
    f < quorumOverlap w1 w2 u := by
  unfold quorumOverlap
  have hSum : 2 * t ≤ w1 + w2 := by
    rw [Nat.two_mul]
    exact Nat.add_le_add hw1 hw2
  have hUF : u + f < w1 + w2 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hu f) (Nat.lt_of_lt_of_le hQuorum hSum)
  have hUF1 : u + (f + 1) ≤ w1 + w2 := by
    rw [← Nat.add_assoc]
    exact hUF
  have hSub : f + 1 ≤ w1 + w2 - u := by
    have h1 := Nat.sub_le_sub_right hUF1 u
    rw [Nat.add_comm u (f + 1), Nat.add_sub_cancel] at h1
    exact h1
  exact hSub

/-- Passing `c2spPeerDasAdmit` implies Tier-1 `C2spPeerDasSpec` (quorum, RFC 6962 `0x00`/`0x01`, append-only, PeerDAS `s >= 16`). -/
theorem c2sp_admit_implies_anti_split_view_and_das (d : C2spPeerDasState)
    (h : c2spPeerDasAdmit d = true) :
    C2spPeerDasSpec d.witnessCount d.byzantineBound d.quorumThreshold d.cosigCount
      d.leafPrefix d.nodePrefix d.prevTreeSize d.nextTreeSize
      d.consistencyValid d.dasDataCols d.dasWithheldCols d.dasSamples := by
  unfold c2spPeerDasAdmit at h
  have ⟨h1, hSamp⟩ := bool_and_elim h
  have ⟨h2, hMinS⟩ := bool_and_elim h1
  have ⟨h3, hWith⟩ := bool_and_elim h2
  have ⟨h4, _⟩ := bool_and_elim h3
  have ⟨h5, hCons⟩ := bool_and_elim h4
  have ⟨h6, hGrow⟩ := bool_and_elim h5
  have ⟨h7, hNode⟩ := bool_and_elim h6
  have ⟨h8, hLeaf⟩ := bool_and_elim h7
  have ⟨h9, _⟩ := bool_and_elim h8
  have ⟨h10, hCosig⟩ := bool_and_elim h9
  have ⟨h11, hQ⟩ := bool_and_elim h10
  have ⟨hWit, _⟩ := bool_and_elim h11
  exact ⟨Nat.le_of_ble_eq_true hWit,
         Nat.le_of_ble_eq_true hQ,
         Nat.le_of_ble_eq_true hCosig,
         Nat.eq_of_beq_eq_true hLeaf,
         Nat.eq_of_beq_eq_true hNode,
         Nat.le_of_ble_eq_true hGrow,
         hCons,
         Nat.le_of_ble_eq_true hWith,
         Nat.le_trans (Nat.le_of_ble_eq_true hMinS) (Nat.le_of_ble_eq_true hSamp)⟩

/-- Any admitted C2SP state forces strictly more than `f` overlapping witnesses across two quorums. -/
theorem c2sp_admit_quorum_overlap_honest (d : C2spPeerDasState) (w1 w2 u : Nat)
    (h : c2spPeerDasAdmit d = true)
    (hw1 : d.quorumThreshold ≤ w1) (hw2 : d.quorumThreshold ≤ w2) (hu : u ≤ d.witnessCount) :
    d.byzantineBound < quorumOverlap w1 w2 u := by
  have ⟨_, hQ, _, _, _, _, _, _, _⟩ := c2sp_admit_implies_anti_split_view_and_das d h
  exact c2sp_quorum_intersection_honest_witness d.witnessCount d.byzantineBound d.quorumThreshold w1 w2 u hQ hw1 hw2 hu

/-- EIP-7594 PeerDAS escape-bound soundness is monotone in sample count (`s1 <= s2`). -/
theorem peerdas_soundness_monotone_in_samples (num den s1 s2 : Nat)
    (hLe : s1 ≤ s2) (hBnd : peerDasEscapeBounded num den s2 = true) :
    peerDasEscapeBounded num den s1 = true := by
  unfold peerDasEscapeBounded at hBnd ⊢
  have h1 : num * pow2Nat s2 ≤ den := Nat.le_of_ble_eq_true hBnd
  have h2 : num * pow2Nat s1 ≤ num * pow2Nat s2 := Nat.mul_le_mul_left num (pow2Nat_mono hLe)
  exact Nat.ble_eq_true_of_le (Nat.le_trans h2 h1)

/-- At least `16` distinct PeerDAS column samples enforces exact `num * 65536 <= den` (`<= 1/65536`). -/
theorem peerdas_sixteen_samples_bound (num den s : Nat)
    (h16 : 16 ≤ s) (hBnd : peerDasEscapeBounded num den s = true) :
    num * 65536 ≤ den := by
  have h16Bnd := peerdas_soundness_monotone_in_samples num den 16 s h16 hBnd
  unfold peerDasEscapeBounded at h16Bnd
  exact Nat.le_of_ble_eq_true h16Bnd

/-- Dropping RFC 6962 `0x00`/`0x01` domain separation (`leafPrefix = nodePrefix`) is rejected. -/
theorem c2sp_rejects_domain_prefix_collision (d : C2spPeerDasState)
    (h : d.leafPrefix = d.nodePrefix) : c2spPeerDasAdmit d = false := by
  cases hc : c2spPeerDasAdmit d with
  | false => rfl
  | true =>
    exfalso
    have ⟨_, _, _, hL, hN, _, _, _, _⟩ := c2sp_admit_implies_anti_split_view_and_das d hc
    rw [hL, hN] at h
    exact Nat.noConfusion h

/-- Under-quorum witness threshold (`2 * t <= n + f`) is unconditionally rejected. -/
theorem c2sp_rejects_underquorum (d : C2spPeerDasState)
    (h : 2 * d.quorumThreshold ≤ d.witnessCount + d.byzantineBound) :
    c2spPeerDasAdmit d = false := by
  unfold c2spPeerDasAdmit
  rw [nat_blt_false_of_ge (d.witnessCount + d.byzantineBound) (2 * d.quorumThreshold) h,
      bool_and_false_right]
  rfl

/-- Non-append-only transparency log rollback (`nextTreeSize < prevTreeSize`) is rejected. -/
theorem c2sp_rejects_tree_rollback (d : C2spPeerDasState)
    (h : d.nextTreeSize < d.prevTreeSize) : c2spPeerDasAdmit d = false := by
  unfold c2spPeerDasAdmit
  rw [nat_ble_false_of_gt d.prevTreeSize d.nextTreeSize h, bool_and_false_right]
  rfl

end ProofDojo.Labs.DecentC2spPeerDas
