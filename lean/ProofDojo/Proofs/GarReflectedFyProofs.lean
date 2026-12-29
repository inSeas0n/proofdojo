/-
  ProofDojo.Proofs.GarReflectedFyProofs — Machine-Checked Proofs for:
    Part A: GAR — Generative Adversarial RL for Formal Theorem Proving (arXiv:2510.11769)
    Part B: Reflected Fenchel-Young Conformal Calibration (arXiv:2612.30058)
    Part C: Constructive Zero-Axiom Non-Vacuity Inhabitants (`[]`)
    Part D: Constructive Zero-Axiom Mutant Disproofs (`m01..m04`, `[]`)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, 0 sorryAx, <= {propext}).
  All statement-level constants live strictly in `ProofDojo.Spec.GarReflectedFySpec` (Kernel #6).
-/
import ProofDojo.Spec.GarReflectedFySpec

namespace ProofDojo.GarReflectedFy

/-! ## Private Pure-Init `Int` & `RatQ` Algebra Helpers (Strictly `<= {propext}`, Proof-Only) -/

private theorem int_add_neg_self (a : Int) : a + -a = 0 := by
  rw [← Int.sub_eq_add_neg, Int.sub_self]

private theorem int_neg_add_self (a : Int) : -a + a = 0 := by
  rw [Int.add_comm, int_add_neg_self]

private theorem int_le_of_sub_nonpos {a b : Int} (h : a - b ≤ 0) : a ≤ b := by
  have h1 : a - b + b ≤ 0 + b := Int.add_le_add h (Int.le_refl b)
  rw [Int.sub_add_cancel, Int.zero_add] at h1
  exact h1

private theorem int_sub_nonpos_of_le {a b : Int} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 : a + -b ≤ b + -b := Int.add_le_add h (Int.le_refl (-b))
  rw [← Int.sub_eq_add_neg, int_add_neg_self] at h1
  exact h1

private theorem int_le_of_mul_le_mul_left_pos {c a b : Int} (hc : (0 : Int) < c)
    (h : c * a ≤ c * b) : a ≤ b := by
  rw [Int.mul_comm c a, Int.mul_comm c b] at h
  exact Int.le_of_mul_le_mul_right h hc

private theorem int_add_cancel9 (A B C D E F G H I : Int) :
    (((A - B + C - D) + (E - F + G - H)) + (I + (F - C) - (E - D)))
    = I + (G - B) - (H - A) := by
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  have step1 :
      A + -B + C + -D + (E + -F + G + -H) + (I + (F + -C) + (-E + D))
      = (I + (G + -B) + (-H + A)) + ((C + -C) + (-D + D) + (E + -E) + (-F + F)) := by
    simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]
  rw [step1, int_add_neg_self, int_neg_add_self, int_add_neg_self, int_neg_add_self]
  simp only [Int.add_zero]

private theorem ratValid_add {a b : RatQ} (ha : ratValid a) (hb : ratValid b) :
    ratValid (ratAdd a b) :=
  Nat.mul_pos ha hb

private theorem ratValid_sub {a b : RatQ} (ha : ratValid a) (hb : ratValid b) :
    ratValid (ratSub a b) :=
  Nat.mul_pos ha hb

private theorem ratValid_mul {a b : RatQ} (ha : ratValid a) (hb : ratValid b) :
    ratValid (ratMul a b) :=
  Nat.mul_pos ha hb

private theorem ratValid_divPos {a b : RatQ} (ha : ratValid a) (hb : (0 : Int) < b.num) :
    ratValid (ratDivPos a b) := by
  unfold ratValid ratDivPos
  have htn : ((b.num.toNat : Nat) : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb)
  have hposInt : (0 : Int) < (b.num.toNat : Int) := by rw [htn]; exact hb
  have hpos : 0 < b.num.toNat := Int.natCast_pos.mp hposInt
  exact Nat.mul_pos ha hpos

private theorem ratEq_refl (a : RatQ) : ratEq a a := rfl

private theorem ratEq_symm {a b : RatQ} (h : ratEq a b) : ratEq b a := h.symm

private theorem ratEq_trans {a b c : RatQ} (hb : ratValid b)
    (hab : ratEq a b) (hbc : ratEq b c) : ratEq a c := by
  unfold ratEq at hab hbc ⊢
  have hbpos : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr hb
  have hbnz : (b.den : Int) ≠ 0 := Int.ne_of_gt hbpos
  apply Int.eq_of_mul_eq_mul_right hbnz
  calc
    a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
    _ = c.num * (a.den : Int) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]

private theorem ratAdd_congr {a1 a2 b1 b2 : RatQ}
    (ha : ratEq a1 a2) (hb : ratEq b1 b2) : ratEq (ratAdd a1 b1) (ratAdd a2 b2) := by
  unfold ratEq at ha hb ⊢
  unfold ratAdd
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc
      a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc
      b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [h1, h2]

private theorem ratSub_congr {a1 a2 b1 b2 : RatQ}
    (ha : ratEq a1 a2) (hb : ratEq b1 b2) : ratEq (ratSub a1 b1) (ratSub a2 b2) := by
  unfold ratEq at ha hb ⊢
  unfold ratSub
  simp only [Int.natCast_mul, Int.sub_mul]
  have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc
      a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc
      b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [h1, h2]

private theorem ratMul_congr {a1 a2 b1 b2 : RatQ}
    (ha : ratEq a1 a2) (hb : ratEq b1 b2) : ratEq (ratMul a1 b1) (ratMul a2 b2) := by
  unfold ratEq at ha hb ⊢
  unfold ratMul
  simp only [Int.natCast_mul]
  calc
    a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]

private theorem ratMul_add (a b c : RatQ) :
    ratEq (ratMul a (ratAdd b c)) (ratAdd (ratMul a b) (ratMul a c)) := by
  unfold ratEq ratMul ratAdd
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  congr 1 <;> simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private theorem ratMul_sub (a b c : RatQ) :
    ratEq (ratMul a (ratSub b c)) (ratSub (ratMul a b) (ratMul a c)) := by
  unfold ratEq ratMul ratSub
  simp only [Int.natCast_mul, Int.mul_sub, Int.sub_mul]
  congr 1 <;> simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private theorem ratSub_mul (a b c : RatQ) :
    ratEq (ratMul (ratSub a b) c) (ratSub (ratMul a c) (ratMul b c)) := by
  unfold ratEq ratMul ratSub
  simp only [Int.natCast_mul, Int.sub_mul]
  congr 1 <;> simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private theorem ratMul_one_left (a : RatQ) : ratEq (ratMul ratOne a) a := by
  unfold ratEq ratMul ratOne
  simp only [Int.one_mul, Nat.one_mul]

private theorem ratMul_assoc (a b c : RatQ) :
    ratEq (ratMul a (ratMul b c)) (ratMul (ratMul a b) c) := by
  unfold ratEq ratMul
  simp only [Int.natCast_mul, Int.mul_assoc]

private theorem ratMul_divPos_cancel {a b : RatQ} (hpos : (0 : Int) < b.num) :
    ratEq (ratMul b (ratDivPos a b)) a := by
  unfold ratEq ratMul ratDivPos
  simp only [Int.natCast_mul]
  have htn : ((b.num.toNat : Nat) : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hpos)
  rw [htn]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private theorem ratNonNeg_add {a b : RatQ} (ha : ratNonNeg a) (hb : ratNonNeg b) :
    ratNonNeg (ratAdd a b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, ?_⟩
  show (0 : Int) ≤ a.num * (b.den : Int) + b.num * (a.den : Int)
  exact Int.add_nonneg
    (Int.mul_nonneg ha.2 (Int.natCast_nonneg b.den))
    (Int.mul_nonneg hb.2 (Int.natCast_nonneg a.den))

private theorem ratNonNeg_mul {a b : RatQ} (ha : ratNonNeg a) (hb : ratNonNeg b) :
    ratNonNeg (ratMul a b) :=
  ⟨Nat.mul_pos ha.1 hb.1, Int.mul_nonneg ha.2 hb.2⟩

private theorem ratNonNeg_of_ratEq {a b : RatQ}
    (ha : ratValid a) (hb : ratNonNeg b) (heq : ratEq a b) : ratNonNeg a := by
  refine ⟨ha, ?_⟩
  unfold ratEq at heq
  have hbd : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr hb.1
  have hrhs : (0 : Int) ≤ b.num * (a.den : Int) := Int.mul_nonneg hb.2 (Int.natCast_nonneg a.den)
  have hlhs : (0 : Int) * (b.den : Int) ≤ a.num * (b.den : Int) := by
    rw [Int.zero_mul, heq]; exact hrhs
  exact Int.le_of_mul_le_mul_right hlhs hbd

private theorem ratLe_of_ratEq_right {a b c : RatQ}
    (hb : ratValid b) (hle : ratLe a b) (heq : ratEq b c) : ratLe a c := by
  unfold ratLe at hle ⊢
  unfold ratEq at heq
  have hbd : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr hb
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg c.den)
  have h2 : b.num * (a.den : Int) * (c.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      b.num * (a.den : Int) * (c.den : Int)
          = (b.num * (c.den : Int)) * (a.den : Int) := by
              rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [heq]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
              rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have hswap : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [hswap, ← h2]
    exact h1
  exact Int.le_of_mul_le_mul_right h3 hbd

private theorem ratLe_add_right {a b : RatQ} (_ha : ratValid a) (hb : ratNonNeg b) :
    ratLe a (ratAdd a b) := by
  unfold ratLe ratAdd
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : a.num * ((a.den : Int) * (b.den : Int)) = a.num * (b.den : Int) * (a.den : Int) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have h2 : (0 : Int) ≤ b.num * (a.den : Int) * (a.den : Int) :=
    Int.mul_nonneg (Int.mul_nonneg hb.2 (Int.natCast_nonneg a.den)) (Int.natCast_nonneg a.den)
  rw [h1]
  have h3 := Int.add_le_add (Int.le_refl (a.num * (b.den : Int) * (a.den : Int))) h2
  rw [Int.add_zero] at h3
  exact h3

private theorem ratLe_add_left {a b : RatQ} (ha : ratNonNeg a) (_hb : ratValid b) :
    ratLe b (ratAdd a b) := by
  unfold ratLe ratAdd
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : b.num * ((a.den : Int) * (b.den : Int)) = b.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc]
  have h2 : (0 : Int) ≤ a.num * (b.den : Int) * (b.den : Int) :=
    Int.mul_nonneg (Int.mul_nonneg ha.2 (Int.natCast_nonneg b.den)) (Int.natCast_nonneg b.den)
  rw [h1]
  have h3 := Int.add_le_add h2 (Int.le_refl (b.num * (a.den : Int) * (b.den : Int)))
  rw [Int.zero_add] at h3
  exact h3

private theorem ratLe_trans {a b c : RatQ} (hb : ratValid b)
    (hab : ratLe a b) (hbc : ratLe b c) : ratLe a c := by
  unfold ratLe at hab hbc ⊢
  have hbd : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr hb
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.natCast_nonneg c.den)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.natCast_nonneg a.den)
  have hswap1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h12 : a.num * (b.den : Int) * (c.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.le_trans h1 (by rw [hswap1]; exact h2)
  have hswapL : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have hswapR : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
  have hfinal : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    rw [hswapL, hswapR]; exact h12
  exact Int.le_of_mul_le_mul_right hfinal hbd

private theorem ratAdd_comm (a b : RatQ) : ratEq (ratAdd a b) (ratAdd b a) := by
  unfold ratEq ratAdd
  simp only [Int.natCast_mul, Int.add_mul]
  rw [Int.add_comm]
  congr 1 <;> simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private theorem ratAdd_assoc (a b c : RatQ) :
    ratEq (ratAdd (ratAdd a b) c) (ratAdd a (ratAdd b c)) := by
  unfold ratEq ratAdd
  simp only [Int.natCast_mul, Int.add_mul]
  rw [Int.add_assoc]
  congr 1
  · simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  · congr 1 <;> simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private theorem ratAdd_zero_right (a : RatQ) : ratEq (ratAdd a ratZero) a := by
  unfold ratEq ratAdd ratZero
  simp only [Int.natCast_mul, Int.zero_mul, Int.add_zero]
  have h1 : ((1 : Nat) : Int) = 1 := rfl
  rw [h1, Int.mul_one, Int.mul_one]

private theorem ratSub_add_rearr (a b c d : RatQ) :
    ratEq (ratSub (ratAdd (ratSub a b) c) d) (ratAdd (ratSub a b) (ratSub c d)) := by
  unfold ratEq ratAdd ratSub
  simp only [Int.natCast_mul, Int.add_mul, Int.sub_mul]
  have ha : a.num * (b.den : Int) * (c.den : Int) * (d.den : Int) *
      ((a.den : Int) * (b.den : Int) * ((c.den : Int) * (d.den : Int)))
      = a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) *
      ((a.den : Int) * (b.den : Int) * (c.den : Int) * (d.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hb : b.num * (a.den : Int) * (c.den : Int) * (d.den : Int) *
      ((a.den : Int) * (b.den : Int) * ((c.den : Int) * (d.den : Int)))
      = b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) *
      ((a.den : Int) * (b.den : Int) * (c.den : Int) * (d.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hc : c.num * ((a.den : Int) * (b.den : Int)) * (d.den : Int) *
      ((a.den : Int) * (b.den : Int) * ((c.den : Int) * (d.den : Int)))
      = c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) *
      ((a.den : Int) * (b.den : Int) * (c.den : Int) * (d.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hd : d.num * ((a.den : Int) * (b.den : Int) * (c.den : Int)) *
      ((a.den : Int) * (b.den : Int) * ((c.den : Int) * (d.den : Int)))
      = d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) *
      ((a.den : Int) * (b.den : Int) * (c.den : Int) * (d.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [ha, hb, hc, hd]
  simp only [Int.sub_eq_add_neg, Int.add_assoc]

private theorem ratSub_add_rearr_alt (e f g h : RatQ) :
    ratEq (ratSub (ratAdd (ratSub e f) g) h) (ratAdd (ratSub g h) (ratSub e f)) := by
  unfold ratEq ratAdd ratSub
  simp only [Int.natCast_mul, Int.add_mul, Int.sub_mul]
  have he : e.num * (f.den : Int) * (g.den : Int) * (h.den : Int) *
      ((g.den : Int) * (h.den : Int) * ((e.den : Int) * (f.den : Int)))
      = e.num * (f.den : Int) * ((g.den : Int) * (h.den : Int)) *
      ((e.den : Int) * (f.den : Int) * (g.den : Int) * (h.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hf : f.num * (e.den : Int) * (g.den : Int) * (h.den : Int) *
      ((g.den : Int) * (h.den : Int) * ((e.den : Int) * (f.den : Int)))
      = f.num * (e.den : Int) * ((g.den : Int) * (h.den : Int)) *
      ((e.den : Int) * (f.den : Int) * (g.den : Int) * (h.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hg : g.num * ((e.den : Int) * (f.den : Int)) * (h.den : Int) *
      ((g.den : Int) * (h.den : Int) * ((e.den : Int) * (f.den : Int)))
      = g.num * (h.den : Int) * ((e.den : Int) * (f.den : Int)) *
      ((e.den : Int) * (f.den : Int) * (g.den : Int) * (h.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hh : h.num * ((e.den : Int) * (f.den : Int) * (g.den : Int)) *
      ((g.den : Int) * (h.den : Int) * ((e.den : Int) * (f.den : Int)))
      = h.num * (g.den : Int) * ((e.den : Int) * (f.den : Int)) *
      ((e.den : Int) * (f.den : Int) * (g.den : Int) * (h.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [he, hf, hg, hh]
  simp only [Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_comm, Int.add_comm]

private theorem ratSub_add_split (i x y : RatQ) :
    ratEq (ratSub (ratAdd i x) y) (ratAdd i (ratSub x y)) := by
  unfold ratEq ratAdd ratSub
  simp only [Int.natCast_mul, Int.add_mul, Int.sub_mul]
  have hi : i.num * (x.den : Int) * (y.den : Int) * ((i.den : Int) * ((x.den : Int) * (y.den : Int)))
      = i.num * ((x.den : Int) * (y.den : Int)) * ((i.den : Int) * (x.den : Int) * (y.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hx : x.num * (i.den : Int) * (y.den : Int) * ((i.den : Int) * ((x.den : Int) * (y.den : Int)))
      = x.num * (y.den : Int) * (i.den : Int) * ((i.den : Int) * (x.den : Int) * (y.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hy : y.num * ((i.den : Int) * (x.den : Int)) * ((i.den : Int) * ((x.den : Int) * (y.den : Int)))
      = y.num * (x.den : Int) * (i.den : Int) * ((i.den : Int) * (x.den : Int) * (y.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hi, hx, hy]
  simp only [Int.sub_eq_add_neg, Int.add_assoc]

private theorem ratCancel_four (c d e f : RatQ) :
    ratEq (ratAdd (ratAdd (ratSub c d) (ratSub e f)) (ratSub (ratSub f c) (ratSub e d))) ratZero := by
  unfold ratEq ratAdd ratSub ratZero
  simp only [Int.natCast_mul, Int.add_mul, Int.sub_mul, Int.zero_mul]
  have h1c : ((1 : Nat) : Int) = 1 := rfl
  simp only [h1c, Int.mul_one]
  have hc : c.num * (d.den : Int) * ((e.den : Int) * (f.den : Int)) *
      ((f.den : Int) * (c.den : Int) * ((e.den : Int) * (d.den : Int)))
      = c.num * (f.den : Int) * ((e.den : Int) * (d.den : Int)) *
      ((c.den : Int) * (d.den : Int) * ((e.den : Int) * (f.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hd : d.num * (c.den : Int) * ((e.den : Int) * (f.den : Int)) *
      ((f.den : Int) * (c.den : Int) * ((e.den : Int) * (d.den : Int)))
      = d.num * (e.den : Int) * ((f.den : Int) * (c.den : Int)) *
      ((c.den : Int) * (d.den : Int) * ((e.den : Int) * (f.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have he : e.num * (f.den : Int) * ((c.den : Int) * (d.den : Int)) *
      ((f.den : Int) * (c.den : Int) * ((e.den : Int) * (d.den : Int)))
      = e.num * (d.den : Int) * ((f.den : Int) * (c.den : Int)) *
      ((c.den : Int) * (d.den : Int) * ((e.den : Int) * (f.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hf : f.num * (e.den : Int) * ((c.den : Int) * (d.den : Int)) *
      ((f.den : Int) * (c.den : Int) * ((e.den : Int) * (d.den : Int)))
      = f.num * (c.den : Int) * ((e.den : Int) * (d.den : Int)) *
      ((c.den : Int) * (d.den : Int) * ((e.den : Int) * (f.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hc, hd, he, hf]
  generalize (c.num * (f.den : Int) * ((e.den : Int) * (d.den : Int)) * ((c.den : Int) * (d.den : Int) * ((e.den : Int) * (f.den : Int)))) = C
  generalize (d.num * (e.den : Int) * ((f.den : Int) * (c.den : Int)) * ((c.den : Int) * (d.den : Int) * ((e.den : Int) * (f.den : Int)))) = D
  generalize (e.num * (d.den : Int) * ((f.den : Int) * (c.den : Int)) * ((c.den : Int) * (d.den : Int) * ((e.den : Int) * (f.den : Int)))) = E
  generalize (f.num * (c.den : Int) * ((e.den : Int) * (d.den : Int)) * ((c.den : Int) * (d.den : Int) * ((e.den : Int) * (f.den : Int)))) = F
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  have hre : C + -D + (E + -F) + (F + -C + (-E + D))
      = (C + -C) + (-D + D) + (E + -E) + (-F + F) := by
    simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]
  rw [hre, int_add_neg_self, int_neg_add_self, int_add_neg_self, int_neg_add_self]
  rfl

private theorem ratRegroup_five (a b g h : RatQ) :
    ratEq (ratAdd (ratSub a b) (ratSub g h)) (ratSub (ratSub g b) (ratSub h a)) := by
  unfold ratEq ratAdd ratSub
  simp only [Int.natCast_mul, Int.add_mul, Int.sub_mul]
  have ha : a.num * (b.den : Int) * ((g.den : Int) * (h.den : Int)) *
      ((g.den : Int) * (b.den : Int) * ((h.den : Int) * (a.den : Int)))
      = a.num * (h.den : Int) * ((g.den : Int) * (b.den : Int)) *
      ((a.den : Int) * (b.den : Int) * ((g.den : Int) * (h.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hb : b.num * (a.den : Int) * ((g.den : Int) * (h.den : Int)) *
      ((g.den : Int) * (b.den : Int) * ((h.den : Int) * (a.den : Int)))
      = b.num * (g.den : Int) * ((h.den : Int) * (a.den : Int)) *
      ((a.den : Int) * (b.den : Int) * ((g.den : Int) * (h.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hg : g.num * (h.den : Int) * ((a.den : Int) * (b.den : Int)) *
      ((g.den : Int) * (b.den : Int) * ((h.den : Int) * (a.den : Int)))
      = g.num * (b.den : Int) * ((h.den : Int) * (a.den : Int)) *
      ((a.den : Int) * (b.den : Int) * ((g.den : Int) * (h.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hh : h.num * (g.den : Int) * ((a.den : Int) * (b.den : Int)) *
      ((g.den : Int) * (b.den : Int) * ((h.den : Int) * (a.den : Int)))
      = h.num * (a.den : Int) * ((g.den : Int) * (b.den : Int)) *
      ((a.den : Int) * (b.den : Int) * ((g.den : Int) * (h.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [ha, hb, hg, hh]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]

private theorem ratShuffle6 (x1 y1 x2 y2 i z : RatQ)
    (hx1 : ratValid x1) (hy1 : ratValid y1) (hx2 : ratValid x2)
    (hy2 : ratValid y2) (hi : ratValid i) (hz : ratValid z) :
    ratEq
      (ratAdd (ratAdd (ratAdd x1 y1) (ratAdd x2 y2)) (ratAdd i z))
      (ratAdd (ratAdd i (ratAdd x1 x2)) (ratAdd (ratAdd y1 y2) z)) := by
  have v1 : ratValid (ratAdd x1 y1) := ratValid_add hx1 hy1
  have v2 : ratValid (ratAdd x2 y2) := ratValid_add hx2 hy2
  have p1 : ratEq (ratAdd (ratAdd x1 y1) (ratAdd x2 y2)) (ratAdd (ratAdd x1 x2) (ratAdd y1 y2)) := by
    have s1 := ratAdd_assoc x1 y1 (ratAdd x2 y2)
    have s2 : ratEq (ratAdd y1 (ratAdd x2 y2)) (ratAdd x2 (ratAdd y1 y2)) :=
      ratEq_trans (ratValid_add (ratValid_add hy1 hx2) hy2)
        (ratEq_symm (ratAdd_assoc y1 x2 y2))
        (ratEq_trans (ratValid_add (ratValid_add hx2 hy1) hy2)
          (ratAdd_congr (ratAdd_comm y1 x2) (ratEq_refl y2))
          (ratAdd_assoc x2 y1 y2))
    have s3 := ratAdd_congr (ratEq_refl x1) s2
    have s4 := ratEq_symm (ratAdd_assoc x1 x2 (ratAdd y1 y2))
    exact ratEq_trans (ratValid_add hx1 (ratValid_add hy1 v2)) s1
      (ratEq_trans (ratValid_add hx1 (ratValid_add hx2 (ratValid_add hy1 hy2))) s3 s4)
  have p2 := ratAdd_congr p1 (ratEq_refl (ratAdd i z))
  let A := ratAdd x1 x2
  let B := ratAdd y1 y2
  have hA : ratValid A := ratValid_add hx1 hx2
  have hB : ratValid B := ratValid_add hy1 hy2
  have p3 : ratEq (ratAdd (ratAdd A B) (ratAdd i z)) (ratAdd (ratAdd i A) (ratAdd B z)) := by
    have s1 := ratAdd_assoc A B (ratAdd i z)
    have s2 : ratEq (ratAdd B (ratAdd i z)) (ratAdd i (ratAdd B z)) :=
      ratEq_trans (ratValid_add (ratValid_add hB hi) hz)
        (ratEq_symm (ratAdd_assoc B i z))
        (ratEq_trans (ratValid_add (ratValid_add hi hB) hz)
          (ratAdd_congr (ratAdd_comm B i) (ratEq_refl z))
          (ratAdd_assoc i B z))
    have s3 := ratAdd_congr (ratEq_refl A) s2
    have s4 := ratEq_symm (ratAdd_assoc A i (ratAdd B z))
    have s5 := ratAdd_congr (ratAdd_comm A i) (ratEq_refl (ratAdd B z))
    exact ratEq_trans (ratValid_add hA (ratValid_add hB (ratValid_add hi hz))) s1
      (ratEq_trans (ratValid_add hA (ratValid_add hi (ratValid_add hB hz))) s3
        (ratEq_trans (ratValid_add (ratValid_add hA hi) (ratValid_add hB hz)) s4 s5))
  exact ratEq_trans (ratValid_add (ratValid_add hA hB) (ratValid_add hi hz)) p2 p3

/-- Core 9-variable exact cancellation for the 3-gap reflected FY decomposition (fast & `<= {propext}`). -/
private theorem ratEq_fy3_cancel_core (a b c d e f g h i : RatQ)
    (ha : ratValid a) (hb : ratValid b) (hc : ratValid c) (hd : ratValid d)
    (he : ratValid e) (hf : ratValid f) (hg : ratValid g) (hh : ratValid h) (hi : ratValid i) :
    ratEq
      (ratAdd
        (ratAdd
          (ratSub (ratAdd (ratSub a b) c) d)
          (ratSub (ratAdd (ratSub e f) g) h))
        (ratSub (ratAdd i (ratSub f c)) (ratSub e d)))
      (ratSub (ratAdd i (ratSub g b)) (ratSub h a)) := by
  have s1 := ratAdd_congr
    (ratAdd_congr (ratSub_add_rearr a b c d) (ratSub_add_rearr_alt e f g h))
    (ratSub_add_split i (ratSub f c) (ratSub e d))
  have vab := ratValid_sub ha hb
  have vcd := ratValid_sub hc hd
  have vgh := ratValid_sub hg hh
  have vef := ratValid_sub he hf
  have vz := ratValid_sub (ratValid_sub hf hc) (ratValid_sub he hd)
  have s2 := ratShuffle6 (ratSub a b) (ratSub c d) (ratSub g h) (ratSub e f) i
    (ratSub (ratSub f c) (ratSub e d)) vab vcd vgh vef hi vz
  have s3 := ratAdd_congr
    (ratAdd_congr (ratEq_refl i) (ratRegroup_five a b g h))
    (ratCancel_four c d e f)
  have s4 := ratAdd_zero_right (ratAdd i (ratSub (ratSub g b) (ratSub h a)))
  have s5 := ratEq_symm (ratSub_add_split i (ratSub g b) (ratSub h a))
  have vmid1 := ratValid_add (ratValid_add (ratValid_add vab vcd) (ratValid_add vgh vef)) (ratValid_add hi vz)
  have vmid2 := ratValid_add (ratValid_add hi (ratValid_add vab vgh)) (ratValid_add (ratValid_add vcd vef) vz)
  have vmid3 := ratValid_add (b := ratZero)
    (ratValid_add hi (ratValid_sub (ratValid_sub hg hb) (ratValid_sub hh ha)))
    Nat.zero_lt_one
  have vmid4 := ratValid_add hi (ratValid_sub (ratValid_sub hg hb) (ratValid_sub hh ha))
  exact ratEq_trans vmid1 s1
    (ratEq_trans vmid2 s2
      (ratEq_trans vmid3 s3
        (ratEq_trans vmid4 s4 s5)))

/-! ## Part A: GAR Flagship Theorems (`arXiv:2510.11769`, 6 Theorems) -/

/-- Theorem 1: Prover mastery gain and composer reward are identically `0` whenever Lean kernel
    does not emit `KernelVerdict.accept` (anti-reward-hacking soundness). -/
theorem gar_zero_credit_without_kernel_accept (r : GarRound) (h : r.verdict ≠ .accept) :
    garProverMastery r = 0 ∧ garComposerReward r = 0 := by
  unfold garProverMastery garComposerReward garRoundAdmissible
  cases hv : r.verdict with
  | accept => exact False.elim (h hv)
  | reject => exact ⟨rfl, rfl⟩
  | sorryDetected => exact ⟨rfl, rfl⟩

/-- Theorem 2: Explicit specialization for `sorryDetected` (prover & composer both earn `0`). -/
theorem gar_sorry_detected_zero_credit (r : GarRound) (h : r.verdict = .sorryDetected) :
    garProverMastery r = 0 ∧ garComposerReward r = 0 := by
  apply gar_zero_credit_without_kernel_accept r
  rw [h]
  intro hEq
  cases hEq

/-- Theorem 3: Both GAR prover mastery gain and composer reward stay strictly clamped in `[0, maxReward]`. -/
theorem gar_reward_clamped_in_band (r : GarRound) :
    garProverMastery r ≤ r.maxReward ∧ garComposerReward r ≤ r.maxReward := by
  unfold garProverMastery garComposerReward clampReward
  cases garRoundAdmissible r with
  | false => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | true => exact ⟨Nat.min_le_right _ _, Nat.sub_le _ _⟩

/-- Theorem 4: Fusing two valid non-vacuous tasks preserves validity & non-vacuity, strictly raises
    structural difficulty above both parents, and clamps round rewards inside `[0, maxReward]`. -/
theorem gar_fusion_difficulty_monotone_and_bounded
    (t1 t2 : ComposedTask) (fid : Nat) (r : GarRound)
    (ht1 : taskValid t1 = true) (ht2 : taskValid t2 = true)
    (hr : r.task = fuseTasks t1 t2 fid) :
    taskValid r.task = true ∧
    r.task.nonVacuous = true ∧
    t1.difficulty ≤ r.task.difficulty ∧
    t2.difficulty ≤ r.task.difficulty ∧
    max t1.difficulty t2.difficulty < r.task.difficulty ∧
    garProverMastery r ≤ r.maxReward ∧
    garComposerReward r ≤ r.maxReward := by
  unfold taskValid at ht1 ht2
  rw [Bool.and_eq_true, Bool.and_eq_true] at ht1 ht2
  have hd1 : 1 ≤ t1.difficulty := of_decide_eq_true ht1.2
  have hd2 : 1 ≤ t2.difficulty := of_decide_eq_true ht2.2
  have hsum : 1 ≤ t1.difficulty + t2.difficulty := Nat.le_trans hd1 (Nat.le_add_right _ _)
  have hvalid : taskValid (fuseTasks t1 t2 fid) = true := by
    unfold taskValid fuseTasks
    rw [ht1.1.1, ht2.1.1, ht1.1.2, ht2.1.2]
    simp [hsum]
  have hnv : (fuseTasks t1 t2 fid).nonVacuous = true := by
    unfold fuseTasks
    rw [ht1.1.1, ht2.1.1]
    rfl
  have hlt1 : t1.difficulty < t1.difficulty + t2.difficulty :=
    Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le Nat.zero_lt_one hd2)
  have hlt2 : t2.difficulty < t1.difficulty + t2.difficulty :=
    Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1)
  have hmaxLt : max t1.difficulty t2.difficulty < t1.difficulty + t2.difficulty :=
    Nat.max_lt.mpr ⟨hlt1, hlt2⟩
  have hclamp := gar_reward_clamped_in_band r
  rw [hr]
  exact ⟨hvalid, hnv, Nat.le_add_right _ _, Nat.le_add_left _ _, hmaxLt, hclamp.1, hclamp.2⟩

/-- Theorem 5: Adversarial zero-sum band conservation across GAR rounds. -/
theorem gar_zero_sum_band_conservation (r : GarRound) :
    (garRoundAdmissible r = true → garProverMastery r + garComposerReward r = r.maxReward) ∧
    (garRoundAdmissible r = false → garProverMastery r + garComposerReward r = 0) ∧
    garProverMastery r + garComposerReward r ≤ r.maxReward := by
  unfold garProverMastery garComposerReward clampReward
  cases h : garRoundAdmissible r with
  | false =>
    refine ⟨fun hEq => Bool.noConfusion hEq, fun _ => rfl, Nat.zero_le _⟩
  | true =>
    simp only [↓reduceIte]
    have hsum : min r.rawProverGain r.maxReward + (r.maxReward - min r.rawProverGain r.maxReward) = r.maxReward :=
      Nat.add_sub_of_le (Nat.min_le_right _ _)
    refine ⟨fun _ => hsum, fun hEq => Bool.noConfusion hEq, Nat.le_of_eq hsum⟩

/-- Theorem 6: Multi-round curriculum budget invariance across an arbitrary GAR trajectory. -/
theorem gar_multi_round_budget_conservation :
    ∀ (rs : List GarRound), garTotalProver rs + garTotalComposer rs ≤ garTotalBudget rs
  | [] => Nat.le_refl 0
  | r :: rs => by
    unfold garTotalProver garTotalComposer garTotalBudget
    have hhead := (gar_zero_sum_band_conservation r).2.2
    have htail := gar_multi_round_budget_conservation rs
    have hrearr :
        garProverMastery r + garTotalProver rs + (garComposerReward r + garTotalComposer rs) =
        (garProverMastery r + garComposerReward r) + (garTotalProver rs + garTotalComposer rs) := by
      simp only [Nat.add_assoc, Nat.add_left_comm]
    rw [hrearr]
    exact Nat.add_le_add hhead htail

/-! ## Part B: Reflected Fenchel-Young & Split-Conformal Theorems (`arXiv:2612.30058`, 8 Theorems) -/

/-- Theorem 7: Exact 3-gap reflected Fenchel-Young decomposition and non-negativity over `RatQ`
    (`arXiv:2612.30058` Theorem 2, Eq. 9). -/
theorem reflected_fy_three_gap_identity_and_nonneg (inst : FyInstance) (hv : FyInstanceValid inst) :
    ratEq (reflectedFyScore inst) (reflectedFyGap3 inst) ∧
    ratNonNeg (reflectedFyGap3 inst) ∧
    ratNonNeg (reflectedFyScore inst) := by
  rcases hv with
    ⟨hTh, hThH, hXT, hXH, hPT, hPH, hCT, hCH, hCR, hLam, hLamGt1,
     hOptT, hOptH, hG1, hG2, hG3⟩
  let L := inst.lam
  let L1 := ratSub L ratOne
  let r := reflectedParam inst.theta inst.thetaHat L
  have hL1Pos : (0 : Int) < L1.num := by
    show (0 : Int) < inst.lam.num * ((1 : Nat) : Int) - (1 : Int) * (inst.lam.den : Int)
    have h1c : ((1 : Nat) : Int) = 1 := rfl
    rw [h1c, Int.mul_one, Int.one_mul]
    exact Int.sub_pos.mpr hLamGt1
  have hL1Valid : ratValid L1 := ratValid_sub hLam Nat.zero_lt_one
  have hRValid : ratValid r :=
    ratValid_divPos (ratValid_sub (ratValid_mul hLam hThH) hTh) hL1Pos
  have hL1r : ratEq (ratMul L1 r) (ratSub (ratMul L inst.thetaHat) inst.theta) :=
    ratMul_divPos_cancel hL1Pos

  have ht1 : ratEq (fyPrimalGap inst)
      (ratSub (ratAdd (ratSub (ratMul inst.theta inst.xTheta) inst.psiXTheta) inst.psiXHat)
              (ratMul inst.theta inst.xHat)) :=
    ratSub_congr (ratAdd_congr hOptT (ratEq_refl _)) (ratEq_refl _)

  have ht2a : ratEq (fyDualGap inst)
      (ratMul L (ratSub (ratAdd (ratSub (ratMul inst.thetaHat inst.xHat) inst.psiXHat) inst.psiXTheta)
                        (ratMul inst.thetaHat inst.xTheta))) :=
    ratMul_congr (ratEq_refl L) (ratSub_congr (ratAdd_congr hOptH (ratEq_refl _)) (ratEq_refl _))
  have ht2b : ratEq
      (ratMul L (ratSub (ratAdd (ratSub (ratMul inst.thetaHat inst.xHat) inst.psiXHat) inst.psiXTheta)
                        (ratMul inst.thetaHat inst.xTheta)))
      (ratSub (ratAdd (ratSub (ratMul L (ratMul inst.thetaHat inst.xHat)) (ratMul L inst.psiXHat))
                      (ratMul L inst.psiXTheta))
              (ratMul L (ratMul inst.thetaHat inst.xTheta))) := by
    have s1 := ratMul_sub L (ratAdd (ratSub (ratMul inst.thetaHat inst.xHat) inst.psiXHat) inst.psiXTheta)
                            (ratMul inst.thetaHat inst.xTheta)
    have s2 := ratMul_add L (ratSub (ratMul inst.thetaHat inst.xHat) inst.psiXHat) inst.psiXTheta
    have s3 := ratMul_sub L (ratMul inst.thetaHat inst.xHat) inst.psiXHat
    have s23 := ratEq_trans (ratValid_add (ratValid_mul hLam (ratValid_sub (ratValid_mul hThH hXH) hPH)) (ratValid_mul hLam hPT))
      s2 (ratAdd_congr s3 (ratEq_refl _))
    exact ratEq_trans
      (ratValid_sub (ratValid_mul hLam (ratValid_add (ratValid_sub (ratValid_mul hThH hXH) hPH) hPT))
                    (ratValid_mul hLam (ratValid_mul hThH hXT)))
      s1 (ratSub_congr s23 (ratEq_refl _))
  have ht2 : ratEq (fyDualGap inst)
      (ratSub (ratAdd (ratSub (ratMul L (ratMul inst.thetaHat inst.xHat)) (ratMul L inst.psiXHat))
                      (ratMul L inst.psiXTheta))
              (ratMul L (ratMul inst.thetaHat inst.xTheta))) :=
    ratEq_trans
      (ratValid_mul hLam (ratValid_sub (ratValid_add (ratValid_sub (ratValid_mul hThH hXH) hPH) hPT)
                                       (ratValid_mul hThH hXT)))
      ht2a ht2b

  have ht3a : ratEq (fyReflectionTerm inst)
      (ratSub (ratAdd (ratMul L1 inst.psiConjRefl) (ratMul L1 inst.psiXHat))
              (ratMul L1 (ratMul r inst.xHat))) := by
    have s1 := ratMul_sub L1 (ratAdd inst.psiConjRefl inst.psiXHat) (ratMul r inst.xHat)
    have s2 := ratMul_add L1 inst.psiConjRefl inst.psiXHat
    exact ratEq_trans
      (ratValid_sub (ratValid_mul hL1Valid (ratValid_add hCR hPH))
                    (ratValid_mul hL1Valid (ratValid_mul hRValid hXH)))
      s1 (ratSub_congr s2 (ratEq_refl _))
  have ht3_ph : ratEq (ratMul L1 inst.psiXHat) (ratSub (ratMul L inst.psiXHat) inst.psiXHat) :=
    ratEq_trans (ratValid_sub (ratValid_mul hLam hPH) (ratValid_mul (a := ratOne) Nat.zero_lt_one hPH))
      (ratSub_mul L ratOne inst.psiXHat) (ratSub_congr (ratEq_refl _) (ratMul_one_left _))
  have ht3_rxh : ratEq (ratMul L1 (ratMul r inst.xHat))
      (ratSub (ratMul L (ratMul inst.thetaHat inst.xHat)) (ratMul inst.theta inst.xHat)) := by
    have p1 := ratMul_assoc L1 r inst.xHat
    have p2 := ratMul_congr hL1r (ratEq_refl inst.xHat)
    have p3 := ratSub_mul (ratMul L inst.thetaHat) inst.theta inst.xHat
    have p4 := ratSub_congr (ratEq_symm (ratMul_assoc L inst.thetaHat inst.xHat))
                            (ratEq_refl (ratMul inst.theta inst.xHat))
    have v12 : ratValid (ratMul (ratMul L1 r) inst.xHat) := ratValid_mul (ratValid_mul hL1Valid hRValid) hXH
    have v23 : ratValid (ratMul (ratSub (ratMul L inst.thetaHat) inst.theta) inst.xHat) :=
      ratValid_mul (ratValid_sub (ratValid_mul hLam hThH) hTh) hXH
    have v34 : ratValid (ratSub (ratMul (ratMul L inst.thetaHat) inst.xHat) (ratMul inst.theta inst.xHat)) :=
      ratValid_sub (ratValid_mul (ratValid_mul hLam hThH) hXH) (ratValid_mul hTh hXH)
    exact ratEq_trans v12 p1 (ratEq_trans v23 p2 (ratEq_trans v34 p3 p4))
  have ht3 : ratEq (fyReflectionTerm inst)
      (ratSub (ratAdd (ratMul L1 inst.psiConjRefl) (ratSub (ratMul L inst.psiXHat) inst.psiXHat))
              (ratSub (ratMul L (ratMul inst.thetaHat inst.xHat)) (ratMul inst.theta inst.xHat))) :=
    ratEq_trans
      (ratValid_sub (ratValid_add (ratValid_mul hL1Valid hCR) (ratValid_mul hL1Valid hPH))
                    (ratValid_mul hL1Valid (ratValid_mul hRValid hXH)))
      ht3a (ratSub_congr (ratAdd_congr (ratEq_refl _) ht3_ph) ht3_rxh)

  have hsa : ratEq (reflectedFyScore inst)
      (ratSub (ratAdd (ratMul L1 inst.psiConjRefl) (ratMul L1 inst.psiXTheta))
              (ratMul L1 (ratMul r inst.xTheta))) := by
    have s1 := ratMul_sub L1 (ratAdd inst.psiConjRefl inst.psiXTheta) (ratMul r inst.xTheta)
    have s2 := ratMul_add L1 inst.psiConjRefl inst.psiXTheta
    exact ratEq_trans
      (ratValid_sub (ratValid_mul hL1Valid (ratValid_add hCR hPT))
                    (ratValid_mul hL1Valid (ratValid_mul hRValid hXT)))
      s1 (ratSub_congr s2 (ratEq_refl _))
  have hs_pt : ratEq (ratMul L1 inst.psiXTheta) (ratSub (ratMul L inst.psiXTheta) inst.psiXTheta) :=
    ratEq_trans (ratValid_sub (ratValid_mul hLam hPT) (ratValid_mul (a := ratOne) Nat.zero_lt_one hPT))
      (ratSub_mul L ratOne inst.psiXTheta) (ratSub_congr (ratEq_refl _) (ratMul_one_left _))
  have hs_rxt : ratEq (ratMul L1 (ratMul r inst.xTheta))
      (ratSub (ratMul L (ratMul inst.thetaHat inst.xTheta)) (ratMul inst.theta inst.xTheta)) := by
    have p1 := ratMul_assoc L1 r inst.xTheta
    have p2 := ratMul_congr hL1r (ratEq_refl inst.xTheta)
    have p3 := ratSub_mul (ratMul L inst.thetaHat) inst.theta inst.xTheta
    have p4 := ratSub_congr (ratEq_symm (ratMul_assoc L inst.thetaHat inst.xTheta))
                            (ratEq_refl (ratMul inst.theta inst.xTheta))
    have v12 : ratValid (ratMul (ratMul L1 r) inst.xTheta) := ratValid_mul (ratValid_mul hL1Valid hRValid) hXT
    have v23 : ratValid (ratMul (ratSub (ratMul L inst.thetaHat) inst.theta) inst.xTheta) :=
      ratValid_mul (ratValid_sub (ratValid_mul hLam hThH) hTh) hXT
    have v34 : ratValid (ratSub (ratMul (ratMul L inst.thetaHat) inst.xTheta) (ratMul inst.theta inst.xTheta)) :=
      ratValid_sub (ratValid_mul (ratValid_mul hLam hThH) hXT) (ratValid_mul hTh hXT)
    exact ratEq_trans v12 p1 (ratEq_trans v23 p2 (ratEq_trans v34 p3 p4))
  have hscoreExp : ratEq (reflectedFyScore inst)
      (ratSub (ratAdd (ratMul L1 inst.psiConjRefl) (ratSub (ratMul L inst.psiXTheta) inst.psiXTheta))
              (ratSub (ratMul L (ratMul inst.thetaHat inst.xTheta)) (ratMul inst.theta inst.xTheta))) :=
    ratEq_trans
      (ratValid_sub (ratValid_add (ratValid_mul hL1Valid hCR) (ratValid_mul hL1Valid hPT))
                    (ratValid_mul hL1Valid (ratValid_mul hRValid hXT)))
      hsa (ratSub_congr (ratAdd_congr (ratEq_refl _) hs_pt) hs_rxt)

  have hgap3Exp : ratEq (reflectedFyGap3 inst)
      (ratAdd
        (ratAdd
          (ratSub (ratAdd (ratSub (ratMul inst.theta inst.xTheta) inst.psiXTheta) inst.psiXHat)
                  (ratMul inst.theta inst.xHat))
          (ratSub (ratAdd (ratSub (ratMul L (ratMul inst.thetaHat inst.xHat)) (ratMul L inst.psiXHat))
                          (ratMul L inst.psiXTheta))
                  (ratMul L (ratMul inst.thetaHat inst.xTheta))))
        (ratSub (ratAdd (ratMul L1 inst.psiConjRefl) (ratSub (ratMul L inst.psiXHat) inst.psiXHat))
                (ratSub (ratMul L (ratMul inst.thetaHat inst.xHat)) (ratMul inst.theta inst.xHat)))) :=
    ratAdd_congr (ratAdd_congr ht1 ht2) ht3

  have hcore := ratEq_fy3_cancel_core
    (ratMul inst.theta inst.xTheta) inst.psiXTheta inst.psiXHat (ratMul inst.theta inst.xHat)
    (ratMul L (ratMul inst.thetaHat inst.xHat)) (ratMul L inst.psiXHat)
    (ratMul L inst.psiXTheta) (ratMul L (ratMul inst.thetaHat inst.xTheta))
    (ratMul L1 inst.psiConjRefl)
    (ratValid_mul hTh hXT) hPT hPH (ratValid_mul hTh hXH)
    (ratValid_mul hLam (ratValid_mul hThH hXH)) (ratValid_mul hLam hPH)
    (ratValid_mul hLam hPT) (ratValid_mul hLam (ratValid_mul hThH hXT))
    (ratValid_mul hL1Valid hCR)

  have hvMid1 : ratValid
      (ratAdd
        (ratAdd
          (ratSub (ratAdd (ratSub (ratMul inst.theta inst.xTheta) inst.psiXTheta) inst.psiXHat)
                  (ratMul inst.theta inst.xHat))
          (ratSub (ratAdd (ratSub (ratMul L (ratMul inst.thetaHat inst.xHat)) (ratMul L inst.psiXHat))
                          (ratMul L inst.psiXTheta))
                  (ratMul L (ratMul inst.thetaHat inst.xTheta))))
        (ratSub (ratAdd (ratMul L1 inst.psiConjRefl) (ratSub (ratMul L inst.psiXHat) inst.psiXHat))
                (ratSub (ratMul L (ratMul inst.thetaHat inst.xHat)) (ratMul inst.theta inst.xHat)))) :=
    ratValid_add
      (ratValid_add
        (ratValid_sub (ratValid_add (ratValid_sub (ratValid_mul hTh hXT) hPT) hPH) (ratValid_mul hTh hXH))
        (ratValid_sub (ratValid_add (ratValid_sub (ratValid_mul hLam (ratValid_mul hThH hXH)) (ratValid_mul hLam hPH)) (ratValid_mul hLam hPT))
                      (ratValid_mul hLam (ratValid_mul hThH hXT))))
      (ratValid_sub (ratValid_add (ratValid_mul hL1Valid hCR) (ratValid_sub (ratValid_mul hLam hPH) hPH))
                    (ratValid_sub (ratValid_mul hLam (ratValid_mul hThH hXH)) (ratValid_mul hTh hXH)))

  have hvMid2 : ratValid
      (ratSub (ratAdd (ratMul L1 inst.psiConjRefl) (ratSub (ratMul L inst.psiXTheta) inst.psiXTheta))
              (ratSub (ratMul L (ratMul inst.thetaHat inst.xTheta)) (ratMul inst.theta inst.xTheta))) :=
    ratValid_sub
      (ratValid_add (ratValid_mul hL1Valid hCR) (ratValid_sub (ratValid_mul hLam hPT) hPT))
      (ratValid_sub (ratValid_mul hLam (ratValid_mul hThH hXT)) (ratValid_mul hTh hXT))

  have hgap3_eq_mid2 := ratEq_trans hvMid1 hgap3Exp hcore
  have hid : ratEq (reflectedFyScore inst) (reflectedFyGap3 inst) :=
    ratEq_trans hvMid2 hscoreExp (ratEq_symm hgap3_eq_mid2)

  have hLamNN : ratNonNeg L :=
    ⟨hLam, Int.le_of_lt (Int.lt_trans (Int.natCast_pos.mpr hLam) hLamGt1)⟩
  have hL1NN : ratNonNeg L1 := ⟨hL1Valid, Int.le_of_lt hL1Pos⟩
  have hDualNN : ratNonNeg (fyDualGap inst) := ratNonNeg_mul hLamNN hG2
  have hReflNN : ratNonNeg (fyReflectionTerm inst) := ratNonNeg_mul hL1NN hG3
  have hGap3NN : ratNonNeg (reflectedFyGap3 inst) :=
    ratNonNeg_add (ratNonNeg_add hG1 hDualNN) hReflNN
  have hScoreValid : ratValid (reflectedFyScore inst) :=
    ratValid_mul hL1Valid (ratValid_sub (ratValid_add hCR hPT) (ratValid_mul hRValid hXT))
  have hScoreNN : ratNonNeg (reflectedFyScore inst) :=
    ratNonNeg_of_ratEq hScoreValid hGap3NN hid
  exact ⟨hid, hGap3NN, hScoreNN⟩

/-- Theorem 8: Reflected FY score simultaneously dominates all 3 non-negative gaps
    (`arXiv:2612.30058` Theorem 3, Eq. 11). -/
theorem reflected_fy_score_dominates_each_gap (inst : FyInstance) (hv : FyInstanceValid inst) :
    ratLe (fyPrimalGap inst) (reflectedFyScore inst) ∧
    ratLe (fyDualGap inst) (reflectedFyScore inst) ∧
    ratLe (fyReflectionTerm inst) (reflectedFyScore inst) := by
  have hmain := reflected_fy_three_gap_identity_and_nonneg inst hv
  rcases hv with
    ⟨_, _, _, _, _, _, _, _, _, hLam, hLamGt1,
     _, _, hG1, hG2, hG3⟩
  have hLamNN : ratNonNeg inst.lam :=
    ⟨hLam, Int.le_of_lt (Int.lt_trans (Int.natCast_pos.mpr hLam) hLamGt1)⟩
  have hL1Pos : (0 : Int) < (ratSub inst.lam ratOne).num := by
    show (0 : Int) < inst.lam.num * ((1 : Nat) : Int) - (1 : Int) * (inst.lam.den : Int)
    have h1c : ((1 : Nat) : Int) = 1 := rfl
    rw [h1c, Int.mul_one, Int.one_mul]
    exact Int.sub_pos.mpr hLamGt1
  have hL1NN : ratNonNeg (ratSub inst.lam ratOne) :=
    ⟨ratValid_sub hLam Nat.zero_lt_one, Int.le_of_lt hL1Pos⟩
  have hDualNN : ratNonNeg (fyDualGap inst) := ratNonNeg_mul hLamNN hG2
  have hReflNN : ratNonNeg (fyReflectionTerm inst) := ratNonNeg_mul hL1NN hG3
  have h12NN : ratNonNeg (ratAdd (fyPrimalGap inst) (fyDualGap inst)) := ratNonNeg_add hG1 hDualNN
  have h1_le_12 : ratLe (fyPrimalGap inst) (ratAdd (fyPrimalGap inst) (fyDualGap inst)) :=
    ratLe_add_right hG1.1 hDualNN
  have h2_le_12 : ratLe (fyDualGap inst) (ratAdd (fyPrimalGap inst) (fyDualGap inst)) :=
    ratLe_add_left hG1 hDualNN.1
  have h12_le_3 : ratLe (ratAdd (fyPrimalGap inst) (fyDualGap inst)) (reflectedFyGap3 inst) :=
    ratLe_add_right h12NN.1 hReflNN
  have h3_le_3 : ratLe (fyReflectionTerm inst) (reflectedFyGap3 inst) :=
    ratLe_add_left h12NN hReflNN.1
  have hgap3V : ratValid (reflectedFyGap3 inst) := hmain.2.1.1
  have h1_le_gap3 := ratLe_trans h12NN.1 h1_le_12 h12_le_3
  have h2_le_gap3 := ratLe_trans h12NN.1 h2_le_12 h12_le_3
  exact ⟨ratLe_of_ratEq_right hgap3V h1_le_gap3 (ratEq_symm hmain.1),
         ratLe_of_ratEq_right hgap3V h2_le_gap3 (ratEq_symm hmain.1),
         ratLe_of_ratEq_right hgap3V h3_le_3 (ratEq_symm hmain.1)⟩

/-- Theorem 9: Symmetric reflection (`lam = 2`) recovers SPO+ reflection `r_2 = 2 * thetaHat - theta`
    (`arXiv:2612.30058` Corollary 1). -/
theorem reflected_fy_spo_plus_symmetric_lambda2 (theta thetaHat : RatQ) :
    ratEq (reflectedParam theta thetaHat ⟨2, 1⟩)
          (ratSub (ratScaleInt 2 thetaHat) theta) := by
  unfold ratEq reflectedParam ratDivPos ratSub ratMul ratScaleInt ratOne
  simp only [Int.natCast_mul, Int.one_mul, Nat.one_mul, Nat.mul_one]
  have h1c : ((1 : Nat) : Int) = 1 := rfl
  have hsub : (((2 : Int) * 1 - 1).toNat : Int) = 1 := rfl
  rw [h1c, hsub, Int.mul_one, Int.mul_one]

/-- Theorem 10: Concrete zero-axiom (`[]`) kernel-checked witness showing naive exact-regret
    calibration suffers self-centering traps (`theta = 12` accepted with regret `0 <= 2` yet blows
    up refined `x* = 7/4` to `81/32 > 2`), while Reflected FY rejects `theta = 12` (`18 > 2`),
    admits `theta = 9/10` (`363/200 <= 2`), and strictly improves worst-case regret (`17/32 < 121/200`). -/
theorem reflected_fy_cures_naive_self_centering_witness :
    ratLeB (quadFyGap ⟨12, 1⟩ ⟨2, 1⟩) ⟨2, 1⟩ = true ∧
    ratLeB (quadFyGap ⟨12, 1⟩ ⟨7, 4⟩) ⟨2, 1⟩ = false ∧
    ratLeB (quadReflectedScore2 ⟨12, 1⟩) ⟨2, 1⟩ = false ∧
    ratLeB (quadReflectedScore2 ⟨9, 10⟩) ⟨2, 1⟩ = true ∧
    ratLeB (quadFyGap ⟨9, 10⟩ ⟨7, 4⟩) ⟨17, 32⟩ = true ∧
    ratLeB (quadFyGap ⟨4, 1⟩ ⟨7, 4⟩) ⟨17, 32⟩ = true ∧
    ratLeB (quadFyGap ⟨9, 10⟩ ⟨2, 1⟩) ⟨17, 32⟩ = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Private exact additive cancellation helpers for `reflected_fy_universal_refinement_bound` (strictly `<= {propext}`). -/
private theorem int_regime2_score_poly (u D : Int) :
    ((2 * (4 * D - u) - 2 * D) * (2 * (D * D)) + u * u * D) * (D * D) -
      (4 * D - u) * u * (D * (2 * (D * D)))
    = 3 * ((2 * D - u) * (2 * D - u)) * (D * D * D) := by
  have hlin : 2 * (4 * D - u) - 2 * D = 6 * D - 2 * u := by
    rw [Int.mul_sub]
    have h24 : (2 : Int) * (4 * D) = 8 * D := by rw [← Int.mul_assoc]; rfl
    rw [h24, @Int.sub_eq_add_neg (8 * D), @Int.sub_eq_add_neg (8 * D + _), Int.add_right_comm,
        ← @Int.sub_eq_add_neg (8 * D) (2 * D), ← Int.sub_mul]
    have h82 : (8 : Int) - 2 = 6 := rfl
    rw [h82, Int.sub_eq_add_neg]
  rw [hlin]
  simp only [Int.add_mul, Int.mul_sub, Int.sub_mul]
  have a1 : 6 * D * (2 * (D * D)) * (D * D) = 12 * (D * D * D * D * D) := by
    calc 6 * D * (2 * (D * D)) * (D * D)
        = (6 * 2) * (D * D * D * D * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 12 * (D * D * D * D * D) := rfl
  have a2 : 2 * u * (2 * (D * D)) * (D * D) = 4 * (u * D * D * D * D) := by
    calc 2 * u * (2 * (D * D)) * (D * D)
        = (2 * 2) * (u * D * D * D * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 4 * (u * D * D * D * D) := rfl
  have a3 : u * u * D * (D * D) = 1 * (u * u * D * D * D) := by
    rw [Int.one_mul]; simp only [Int.mul_assoc]
  have a4 : 4 * D * u * (D * (2 * (D * D))) = 8 * (u * D * D * D * D) := by
    calc 4 * D * u * (D * (2 * (D * D)))
        = (4 * 2) * (u * D * D * D * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 8 * (u * D * D * D * D) := rfl
  have a5 : u * u * (D * (2 * (D * D))) = 2 * (u * u * D * D * D) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have b1 : 3 * (2 * D * (2 * D)) * (D * D * D) = 12 * (D * D * D * D * D) := by
    calc 3 * (2 * D * (2 * D)) * (D * D * D)
        = (3 * 2 * 2) * (D * D * D * D * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 12 * (D * D * D * D * D) := rfl
  have b2 : 3 * (2 * D * u) * (D * D * D) = 6 * (u * D * D * D * D) := by
    calc 3 * (2 * D * u) * (D * D * D)
        = (3 * 2) * (u * D * D * D * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 6 * (u * D * D * D * D) := rfl
  have b3 : 3 * (u * (2 * D)) * (D * D * D) = 6 * (u * D * D * D * D) := by
    calc 3 * (u * (2 * D)) * (D * D * D)
        = (3 * 2) * (u * D * D * D * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 6 * (u * D * D * D * D) := rfl
  have b4 : 3 * (u * u) * (D * D * D) = 3 * (u * u * D * D * D) := by
    simp only [Int.mul_assoc]
  rw [a1, a2, a3, a4, a5, b1, b2, b3, b4]
  generalize (D * D * D * D * D) = P
  generalize (u * D * D * D * D) = Q
  generalize (u * u * D * D * D) = R
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  have hL :
      12 * P + -(4 * Q) + 1 * R + (-(8 * Q) + 2 * R)
      = 12 * P + (-(4 * Q) + -(8 * Q)) + (1 * R + 2 * R) := by
    simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]
  have hR :
      12 * P + -(6 * Q) + (-(6 * Q) + 3 * R)
      = 12 * P + (-(6 * Q) + -(6 * Q)) + 3 * R := by
    simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]
  rw [hL, hR]
  have hQ : -(4 * Q) + -(8 * Q) = -(6 * Q) + -(6 * Q) := by
    rw [← Int.neg_add, ← Int.neg_add, ← Int.add_mul, ← Int.add_mul]
    rfl
  have hRc : 1 * R + 2 * R = 3 * R := by rw [← Int.add_mul]; rfl
  rw [hQ, hRc]

private theorem int_regime2_gap_poly (u D : Int) :
    ((u * u * 32 + 49 * (2 * (D * D))) * (D * 4) - u * 7 * (2 * (D * D) * 32)) * 32
    = 256 * ((7 * D - 4 * u) * (7 * D - 4 * u)) * D := by
  simp only [Int.add_mul, Int.mul_sub, Int.sub_mul]
  have s1 : u * u * 32 * (D * 4) * 32 = 4096 * (u * u * D) := by
    calc u * u * 32 * (D * 4) * 32
        = (32 * 4 * 32) * (u * u * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 4096 * (u * u * D) := rfl
  have s2 : 49 * (2 * (D * D)) * (D * 4) * 32 = 12544 * (D * D * D) := by
    calc 49 * (2 * (D * D)) * (D * 4) * 32
        = (49 * 2 * 4 * 32) * (D * D * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 12544 * (D * D * D) := rfl
  have s3 : u * 7 * (2 * (D * D) * 32) * 32 = 14336 * (u * D * D) := by
    calc u * 7 * (2 * (D * D) * 32) * 32
        = (7 * 2 * 32 * 32) * (u * D * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 14336 * (u * D * D) := rfl
  have s4 : 256 * (7 * D * (7 * D)) * D = 12544 * (D * D * D) := by
    calc 256 * (7 * D * (7 * D)) * D
        = (256 * 7 * 7) * (D * D * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 12544 * (D * D * D) := rfl
  have s5 : 256 * (7 * D * (4 * u)) * D = 7168 * (u * D * D) := by
    calc 256 * (7 * D * (4 * u)) * D
        = (256 * 7 * 4) * (u * D * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 7168 * (u * D * D) := rfl
  have s6 : 256 * (4 * u * (7 * D)) * D = 7168 * (u * D * D) := by
    calc 256 * (4 * u * (7 * D)) * D
        = (256 * 4 * 7) * (u * D * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 7168 * (u * D * D) := rfl
  have s7 : 256 * (4 * u * (4 * u)) * D = 4096 * (u * u * D) := by
    calc 256 * (4 * u * (4 * u)) * D
        = (256 * 4 * 4) * (u * u * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 4096 * (u * u * D) := rfl
  rw [s1, s2, s3, s4, s5, s6, s7]
  generalize (u * u * D) = A
  generalize (D * D * D) = B
  generalize (u * D * D) = C
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  have h14 : -(14336 * C) = -(7168 * C) + -(7168 * C) := by
    rw [← Int.neg_add, ← Int.add_mul]; rfl
  rw [h14]
  simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]

private theorem int_regime3_gap_poly (u D : Int) :
    (((2 * u - 2 * D) * 32 + 49 * D) * (D * 4) - u * 7 * (D * 32)) * 32
    = (8 * u - 15 * D) * (128 * D) := by
  simp only [Int.add_mul, Int.sub_mul]
  have a1 : 2 * u * 32 * (D * 4) * 32 = 8192 * (u * D) := by
    calc 2 * u * 32 * (D * 4) * 32
        = (2 * 32 * 4 * 32) * (u * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 8192 * (u * D) := rfl
  have a2 : 2 * D * 32 * (D * 4) * 32 = 8192 * (D * D) := by
    calc 2 * D * 32 * (D * 4) * 32
        = (2 * 32 * 4 * 32) * (D * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 8192 * (D * D) := rfl
  have a3 : 49 * D * (D * 4) * 32 = 6272 * (D * D) := by
    calc 49 * D * (D * 4) * 32
        = (49 * 4 * 32) * (D * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 6272 * (D * D) := rfl
  have a4 : u * 7 * (D * 32) * 32 = 7168 * (u * D) := by
    calc u * 7 * (D * 32) * 32
        = (7 * 32 * 32) * (u * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 7168 * (u * D) := rfl
  have a5 : 8 * u * (128 * D) = 1024 * (u * D) := by
    calc 8 * u * (128 * D)
        = (8 * 128) * (u * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 1024 * (u * D) := rfl
  have a6 : 15 * D * (128 * D) = 1920 * (D * D) := by
    calc 15 * D * (128 * D)
        = (15 * 128) * (D * D) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 1920 * (D * D) := rfl
  rw [a1, a2, a3, a4, a5, a6]
  generalize (u * D) = X
  generalize (D * D) = Y
  simp only [Int.sub_eq_add_neg]
  have hre : 8192 * X + -(8192 * Y) + 6272 * Y + -(7168 * X)
             = (8192 * X + -(7168 * X)) + (-(8192 * Y) + 6272 * Y) := by
    simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]
  rw [hre]
  have hX : 8192 * X + -(7168 * X) = 1024 * X := by
    rw [← Int.sub_eq_add_neg, ← Int.sub_mul]; rfl
  have hY : -(8192 * Y) + 6272 * Y = -(1920 * Y) := by
    rw [Int.add_comm, ← Int.sub_eq_add_neg, ← Int.sub_mul]
    have hnum : (6272 : Int) - 8192 = -1920 := rfl
    rw [hnum, Int.neg_mul]
  rw [hX, hY]

/-- Theorem 11: Universal rational refinement bound: for EVERY valid `theta : RatQ` inside the
    Reflected FY calibrated set `U_{2,2}(2)`, the refined decision `x* = 7/4` guarantees regret
    `<= 17/32` (strictly below nominal worst-case regret `121/200` at `theta = 9/10`). -/
theorem reflected_fy_universal_refinement_bound (theta : RatQ)
    (hv : ratValid theta) (hin : ratLe (quadReflectedScore2 theta) ⟨2, 1⟩) :
    ratLe (quadFyGap theta ⟨7, 4⟩) ⟨17, 32⟩ := by
  rcases theta with ⟨u, d⟩
  unfold ratValid at hv
  dsimp only at hv
  have hdPos : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hv
  have hdNN : (0 : Int) ≤ (d : Int) := Int.le_of_lt hdPos
  if hneg : u < 0 then
    -- Regime 1: u < 0 => S_2(u/d, 2) = (6d - 2u)/d > 6 > 2, contradiction
    exfalso
    unfold quadReflectedScore2 quadFyGap quadOptX quadPsi quadPsiConj fyGap
           ratSub ratAdd ratMul ratScaleInt ratZero ratLe at hin
    simp only [hneg, ↓reduceIte, Nat.one_mul, Int.one_mul, Nat.mul_one] at hin
    have h4d_pos : (0 : Int) < 4 * (d : Int) := Int.mul_pos (by decide) hdPos
    have h2d_lt_4d : 2 * (d : Int) < 4 * (d : Int) := by
      have h2d : (0 : Int) < 2 * (d : Int) := Int.mul_pos (by decide) hdPos
      have hadd : 2 * (d : Int) + 0 < 2 * (d : Int) + 2 * (d : Int) :=
        Int.add_lt_add_left h2d (2 * (d : Int))
      rw [Int.add_zero, ← Int.add_mul] at hadd
      exact hadd
    have h4u_gt_4d : 4 * (d : Int) < 4 * (d : Int) - u := by
      have hnu : (0 : Int) < -u := Int.neg_pos_of_neg hneg
      have := Int.add_lt_add_left hnu (4 * (d : Int))
      rw [Int.add_zero, ← Int.sub_eq_add_neg] at this
      exact this
    have h4u : ¬ ((4 : Int) * (d : Int) - u < 0) :=
      Int.not_lt.mpr (Int.le_of_lt (Int.lt_trans h4d_pos h4u_gt_4d))
    have h4u2 : ¬ ((4 : Int) * (d : Int) - u ≤ 2 * (d : Int)) :=
      Int.not_le.mpr (Int.lt_trans h2d_lt_4d h4u_gt_4d)
    have hcast1 : ((1 : Nat) : Int) = 1 := rfl
    have hcast2 : ((2 : Nat) : Int) = 2 := rfl
    simp only [hcast1, Int.mul_one, h4u, h4u2, ↓reduceIte, Int.natCast_mul, hcast2,
               Int.mul_zero, Int.zero_mul, Int.add_zero, Int.sub_zero] at hin
    have h2d_pos : (0 : Int) < 2 * (d : Int) := Int.mul_pos (by decide) hdPos
    have hhin : (2 * (4 * (d : Int) - u) - 2 * (d : Int)) * (2 * (d : Int)) ≤
                (2 * (d : Int)) * (2 * (d : Int)) := by
      have s1 : (2 * (4 * (d : Int) - u) - 2 * (d : Int)) * 2 * (d : Int) =
                (2 * (4 * (d : Int) - u) - 2 * (d : Int)) * (2 * (d : Int)) := Int.mul_assoc _ _ _
      have s2 : 2 * ((d : Int) * 2 * (d : Int)) = (2 * (d : Int)) * (2 * (d : Int)) := by
        simp only [Int.mul_left_comm, Int.mul_comm]
      rw [← s1, ← s2]
      exact hin
    have hcut : 2 * (4 * (d : Int) - u) - 2 * (d : Int) ≤ 2 * (d : Int) :=
      Int.le_of_mul_le_mul_right hhin h2d_pos
    have hlt_lhs : 4 * (d : Int) < 2 * (4 * (d : Int) - u) - 2 * (d : Int) := by
      have h1 : 2 * (4 * (d : Int)) < 2 * (4 * (d : Int) - u) := by
        have hpos2 : (0 : Int) < 2 := by decide
        have hd0 : (0 : Int) < (4 * (d : Int) - u) - 4 * (d : Int) := Int.sub_pos.mpr h4u_gt_4d
        have hm := Int.mul_pos hpos2 hd0
        rw [Int.mul_sub] at hm
        exact Int.sub_pos.mp hm
      have h2 : 2 * (4 * (d : Int)) - 2 * (d : Int) = 6 * (d : Int) := by
        rw [← Int.mul_assoc]
        have h24 : (2 : Int) * 4 = 8 := rfl
        rw [h24, ← Int.sub_mul]
        rfl
      have h3 : 6 * (d : Int) < 2 * (4 * (d : Int) - u) - 2 * (d : Int) := by
        rw [← h2]
        exact Int.add_lt_add_right h1 (-(2 * (d : Int)))
      have h46 : 4 * (d : Int) < 6 * (d : Int) := by
        have hp : (0 : Int) < (6 - 4) * (d : Int) := Int.mul_pos (by decide) hdPos
        rw [Int.sub_mul] at hp
        exact Int.sub_pos.mp hp
      exact Int.lt_trans h46 h3
    have h2lt4 : 2 * (d : Int) < 4 * (d : Int) := h2d_lt_4d
    exact Int.not_le.mpr (Int.lt_trans h2lt4 hlt_lhs) hcut
  else
    have huNN : (0 : Int) ≤ u := Int.not_lt.mp hneg
    if hle2 : u ≤ 2 * (d : Int) then
      -- Regime 2: 0 <= u <= 2d => 3*(2d - u)^2 <= 4*d^2 => (7d - 4u)^2 <= 17*d^2
      have h3t2 : 3 * ((2 * (d : Int) - u) * (2 * (d : Int) - u)) ≤ 4 * ((d : Int) * (d : Int)) := by
        unfold quadReflectedScore2 quadFyGap quadOptX quadPsi quadPsiConj fyGap
               ratSub ratAdd ratMul ratScaleInt ratZero ratLe at hin
        simp only [hneg, hle2, ↓reduceIte, Nat.one_mul, Int.one_mul, Nat.mul_one] at hin
        have hcast1 : ((1 : Nat) : Int) = 1 := rfl
        have hcast2 : ((2 : Nat) : Int) = 2 := rfl
        simp only [hcast1, Int.mul_one] at hin
        if heq2 : u = 2 * (d : Int) then
          rw [heq2, Int.sub_self, Int.mul_zero, Int.mul_zero]
          exact Int.mul_nonneg (by decide) (Int.mul_nonneg hdNN hdNN)
        else
          have huLt2 : u < 2 * (d : Int) :=
            if hlt : u < 2 * (d : Int) then hlt
            else False.elim (heq2 (Int.le_antisymm hle2 (Int.not_lt.mp hlt)))
          have h4u_gt_2d : 2 * (d : Int) < 4 * (d : Int) - u := by
            have hdiff : (0 : Int) < 2 * (d : Int) - u := Int.sub_pos.mpr huLt2
            have hadd := Int.add_lt_add_left hdiff (2 * (d : Int))
            rw [Int.add_zero] at hadd
            have heq4 : 2 * (d : Int) + (2 * (d : Int) - u) = 4 * (d : Int) - u := by
              rw [Int.sub_eq_add_neg, ← Int.add_assoc, ← Int.add_mul, ← Int.sub_eq_add_neg]
              rfl
            rw [heq4] at hadd
            exact hadd
          have h2dPos : (0 : Int) < 2 * (d : Int) := Int.mul_pos (by decide) hdPos
          have h4uNotNeg : ¬ ((4 : Int) * (d : Int) - u < 0) :=
            Int.not_lt.mpr (Int.le_of_lt (Int.lt_trans h2dPos h4u_gt_2d))
          have h4uGt2 : ¬ ((4 : Int) * (d : Int) - u ≤ 2 * (d : Int)) :=
            Int.not_le.mpr h4u_gt_2d
          simp only [h4uNotNeg, h4uGt2, ↓reduceIte, Int.natCast_mul, hcast2] at hin
          have hpoly := int_regime2_score_poly u (d : Int)
          have hrhs : 2 * ((d : Int) * (2 * ((d : Int) * (d : Int))) * ((d : Int) * (d : Int))) =
                      4 * ((d : Int) * (d : Int)) * ((d : Int) * (d : Int) * (d : Int)) := by
            calc 2 * ((d : Int) * (2 * ((d : Int) * (d : Int))) * ((d : Int) * (d : Int)))
                = (2 * 2) * ((d : Int) * (d : Int) * ((d : Int) * (d : Int) * (d : Int))) := by
                    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            _ = 4 * ((d : Int) * (d : Int) * ((d : Int) * (d : Int) * (d : Int))) := rfl
            _ = 4 * ((d : Int) * (d : Int)) * ((d : Int) * (d : Int) * (d : Int)) := by
                    simp only [Int.mul_assoc]
          rw [hpoly, hrhs] at hin
          have hd3Pos : (0 : Int) < (d : Int) * (d : Int) * (d : Int) :=
            Int.mul_pos (Int.mul_pos hdPos hdPos) hdPos
          exact Int.le_of_mul_le_mul_right hin hd3Pos
      let t : Int := 2 * (d : Int) - u
      have htNN : (0 : Int) ≤ t := Int.sub_nonneg.mpr hle2
      have h3t2' : 3 * (t * t) ≤ 4 * ((d : Int) * (d : Int)) := h3t2
      -- Prove 5*t <= 6*d from 3*t^2 <= 4*d^2
      have h5t : 5 * t ≤ 6 * (d : Int) := by
        if hgt : 6 * (d : Int) < 5 * t then
          exfalso
          have hdiff : (0 : Int) < 5 * t - 6 * (d : Int) := Int.sub_pos.mpr hgt
          have hsumPos : (0 : Int) < 5 * t + 6 * (d : Int) :=
            Int.lt_of_lt_of_le (Int.mul_pos (by decide : (0 : Int) < 6) hdPos)
              (by
                have h0 := Int.add_le_add (Int.mul_nonneg (by decide : (0 : Int) ≤ 5) htNN) (Int.le_refl (6 * (d : Int)))
                rw [Int.zero_add] at h0
                exact h0)
          have hprodPos : (0 : Int) < (5 * t - 6 * (d : Int)) * (5 * t + 6 * (d : Int)) :=
            Int.mul_pos hdiff hsumPos
          have hexp : (5 * t - 6 * (d : Int)) * (5 * t + 6 * (d : Int))
                      = 25 * (t * t) - 36 * ((d : Int) * (d : Int)) := by
            rw [Int.sub_mul, Int.mul_add, Int.mul_add]
            have hcomm : 5 * t * (6 * (d : Int)) = 6 * (d : Int) * (5 * t) := Int.mul_comm _ _
            have h25 : 5 * t * (5 * t) = 25 * (t * t) := by
              calc 5 * t * (5 * t) = (5 * 5) * (t * t) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
              _ = 25 * (t * t) := rfl
            have h36 : 6 * (d : Int) * (6 * (d : Int)) = 36 * ((d : Int) * (d : Int)) := by
              calc 6 * (d : Int) * (6 * (d : Int))
                  = (6 * 6) * ((d : Int) * (d : Int)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
              _ = 36 * ((d : Int) * (d : Int)) := rfl
            rw [hcomm, h25, h36]
            generalize (6 * (d : Int) * (5 * t)) = M
            rw [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, ← Int.add_assoc M,
                int_add_neg_self, Int.zero_add, ← Int.sub_eq_add_neg]
          rw [hexp] at hprodPos
          have hlt25 : 36 * ((d : Int) * (d : Int)) < 25 * (t * t) := Int.sub_pos.mp hprodPos
          have hlt75 : 3 * (36 * ((d : Int) * (d : Int))) < 3 * (25 * (t * t)) := by
            have hp := Int.mul_pos (by decide : (0 : Int) < 3) (Int.sub_pos.mpr hlt25)
            rw [Int.mul_sub] at hp
            exact Int.sub_pos.mp hp
          have h75_eq : 3 * (25 * (t * t)) = 25 * (3 * (t * t)) := by
            simp only [Int.mul_left_comm]
          have hle100 : 25 * (3 * (t * t)) ≤ 25 * (4 * ((d : Int) * (d : Int))) :=
            Int.mul_le_mul_of_nonneg_left h3t2' (by decide)
          have h108 : 3 * (36 * ((d : Int) * (d : Int))) = 108 * ((d : Int) * (d : Int)) := by
            rw [← Int.mul_assoc]; rfl
          have h100 : 25 * (4 * ((d : Int) * (d : Int))) = 100 * ((d : Int) * (d : Int)) := by
            rw [← Int.mul_assoc]; rfl
          rw [h75_eq, h108] at hlt75
          rw [h100] at hle100
          have h108lt100 : 108 * ((d : Int) * (d : Int)) < 100 * ((d : Int) * (d : Int)) :=
            Int.lt_of_lt_of_le hlt75 hle100
          have h100le108 : 100 * ((d : Int) * (d : Int)) ≤ 108 * ((d : Int) * (d : Int)) :=
            Int.mul_le_mul_of_nonneg_right (by decide) (Int.mul_nonneg hdNN hdNN)
          exact Int.not_le.mpr h108lt100 h100le108
        else
          exact Int.not_lt.mp hgt
      -- Bound |5*(4t - d)| <= 19d => (7d - 4u)^2 <= 17*d^2
      have hsq : (7 * (d : Int) - 4 * u) * (7 * (d : Int) - 4 * u) ≤ 17 * ((d : Int) * (d : Int)) := by
        have hrel : 7 * (d : Int) - 4 * u = 4 * t - (d : Int) := by
          change 7 * (d : Int) - 4 * u = 4 * (2 * (d : Int) - u) - (d : Int)
          rw [Int.mul_sub, ← Int.mul_assoc]
          have h42 : (4 : Int) * 2 = 8 := rfl
          rw [h42, @Int.sub_eq_add_neg (8 * (d : Int)), @Int.sub_eq_add_neg (8 * (d : Int) + _),
              Int.add_right_comm, ← @Int.sub_eq_add_neg (8 * (d : Int)) (d : Int)]
          have h81 : 8 * (d : Int) - (d : Int) = 7 * (d : Int) := by
            have h1d : (d : Int) = 1 * (d : Int) := (Int.one_mul _).symm
            conv => lhs; rhs; rw [h1d]
            rw [← Int.sub_mul]
            rfl
          rw [h81, ← Int.sub_eq_add_neg]
        rw [hrel]
        have hlo : -(19 * (d : Int)) ≤ 5 * (4 * t - (d : Int)) := by
          rw [Int.mul_sub, ← Int.mul_assoc]
          have h54 : (5 : Int) * 4 = 20 := rfl
          rw [h54]
          have h20nn : (0 : Int) ≤ 20 * t := Int.mul_nonneg (by decide) htNN
          have h19le5 : -(19 * (d : Int)) ≤ -(5 * (d : Int)) := by
            have hd14 : (0 : Int) ≤ 14 * (d : Int) := Int.mul_nonneg (by decide) hdNN
            have hadd := Int.add_le_add (Int.le_refl (-(19 * (d : Int)))) hd14
            rw [Int.add_zero] at hadd
            have heq : -(19 * (d : Int)) + 14 * (d : Int) = -(5 * (d : Int)) := by
              rw [Int.add_comm, ← Int.sub_eq_add_neg, ← Int.sub_mul]
              have hnum : (14 : Int) - 19 = -5 := rfl
              rw [hnum, Int.neg_mul]
            rw [heq] at hadd
            exact hadd
          have hadd2 := Int.add_le_add h20nn h19le5
          rw [Int.zero_add] at hadd2
          rw [Int.sub_eq_add_neg]
          exact Int.le_trans h19le5 (by
            have h0 := Int.add_le_add h20nn (Int.le_refl (-(5 * (d : Int))))
            rw [Int.zero_add] at h0
            exact h0)
        have hhi : 5 * (4 * t - (d : Int)) ≤ 19 * (d : Int) := by
          rw [Int.mul_sub]
          have h4_5t : 5 * (4 * t) = 4 * (5 * t) := by
            simp only [Int.mul_left_comm]
          rw [h4_5t]
          have h20t : 4 * (5 * t) ≤ 4 * (6 * (d : Int)) := Int.mul_le_mul_of_nonneg_left h5t (by decide)
          have h24 : 4 * (6 * (d : Int)) = 24 * (d : Int) := by rw [← Int.mul_assoc]; rfl
          rw [h24] at h20t
          have hsub := Int.add_le_add h20t (Int.le_refl (-(5 * (d : Int))))
          rw [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg, ← Int.sub_mul] at hsub
          have h24_5 : (24 : Int) - 5 = 19 := rfl
          rw [h24_5] at hsub
          exact hsub
        have hfact1 : (0 : Int) ≤ 19 * (d : Int) - 5 * (4 * t - (d : Int)) := Int.sub_nonneg.mpr hhi
        have hfact2 : (0 : Int) ≤ 19 * (d : Int) + 5 * (4 * t - (d : Int)) := by
          have h0 := Int.add_le_add (Int.le_refl (19 * (d : Int))) hlo
          rw [int_add_neg_self] at h0
          exact h0
        have hprod := Int.mul_nonneg hfact1 hfact2
        have hexp :
            (19 * (d : Int) - 5 * (4 * t - (d : Int))) * (19 * (d : Int) + 5 * (4 * t - (d : Int)))
            = 361 * ((d : Int) * (d : Int)) - 25 * ((4 * t - (d : Int)) * (4 * t - (d : Int))) := by
          rw [Int.sub_mul, Int.mul_add, Int.mul_add]
          have hcomm : 19 * (d : Int) * (5 * (4 * t - (d : Int))) =
                       5 * (4 * t - (d : Int)) * (19 * (d : Int)) := Int.mul_comm _ _
          have h19 : 19 * (d : Int) * (19 * (d : Int)) = 361 * ((d : Int) * (d : Int)) := by
            calc 19 * (d : Int) * (19 * (d : Int))
                = (19 * 19) * ((d : Int) * (d : Int)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            _ = 361 * ((d : Int) * (d : Int)) := rfl
          have h25 : 5 * (4 * t - (d : Int)) * (5 * (4 * t - (d : Int))) =
                     25 * ((4 * t - (d : Int)) * (4 * t - (d : Int))) := by
            calc 5 * (4 * t - (d : Int)) * (5 * (4 * t - (d : Int)))
                = (5 * 5) * ((4 * t - (d : Int)) * (4 * t - (d : Int))) := by
                    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            _ = 25 * ((4 * t - (d : Int)) * (4 * t - (d : Int))) := rfl
          rw [hcomm, h19, h25]
          generalize (5 * (4 * t - (d : Int)) * (19 * (d : Int))) = M
          rw [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, ← Int.add_assoc M,
              int_add_neg_self, Int.zero_add, ← Int.sub_eq_add_neg]
        rw [hexp] at hprod
        have h25le361 : 25 * ((4 * t - (d : Int)) * (4 * t - (d : Int))) ≤ 361 * ((d : Int) * (d : Int)) :=
          Int.sub_nonneg.mp hprod
        have h361le425 : 361 * ((d : Int) * (d : Int)) ≤ 25 * (17 * ((d : Int) * (d : Int))) := by
          rw [← Int.mul_assoc (25 : Int) 17]
          exact Int.mul_le_mul_of_nonneg_right (by decide : (361 : Int) ≤ 25 * 17)
            (Int.mul_nonneg hdNN hdNN)
        exact int_le_of_mul_le_mul_left_pos (by decide : (0 : Int) < 25)
          (Int.le_trans h25le361 h361le425)
      -- Conclude quadFyGap (u/d) (7/4) <= 17/32
      unfold quadFyGap quadPsi quadPsiConj fyGap ratSub ratAdd ratMul ratLe
      simp only [hneg, hle2, ↓reduceIte, Int.natCast_mul, Int.one_mul]
      have h77 : (7 : Int) * 7 = 49 := rfl
      have h2c : ((2 : Nat) : Int) = 2 := rfl
      have h4c : ((4 : Nat) : Int) = 4 := rfl
      have h32c : ((32 : Nat) : Int) = 32 := rfl
      have h32p : (2 : Int) * (4 * 4) = 32 := rfl
      rw [h77, h2c, h4c, h32c, h32p]
      have hid := int_regime2_gap_poly u (d : Int)
      have hrhs : 17 * (2 * ((d : Int) * (d : Int)) * 32 * ((d : Int) * 4)) =
                  256 * (17 * ((d : Int) * (d : Int))) * (d : Int) := by
        calc 17 * (2 * ((d : Int) * (d : Int)) * 32 * ((d : Int) * 4))
            = (2 * 32 * 4) * (17 * ((d : Int) * (d : Int))) * (d : Int) := by
                simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = 256 * (17 * ((d : Int) * (d : Int))) * (d : Int) := rfl
      rw [hid, hrhs]
      exact Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_left hsq (by decide)) hdNN
    else
      if hle4 : u ≤ 4 * (d : Int) then
        -- Regime 3: 2d < u <= 4d => quadFyGap (u/d) (7/4) = (8u - 15d) / (32d) <= 17/32
        unfold quadFyGap quadPsi quadPsiConj fyGap ratSub ratAdd ratMul ratScaleInt ratLe
        simp only [hneg, hle2, ↓reduceIte, Int.natCast_mul, Int.one_mul, Nat.mul_one]
        have h1c : ((1 : Nat) : Int) = 1 := rfl
        have h77 : (7 : Int) * 7 = 49 := rfl
        have h2c : ((2 : Nat) : Int) = 2 := rfl
        have h4c : ((4 : Nat) : Int) = 4 := rfl
        have h32c : ((32 : Nat) : Int) = 32 := rfl
        have h32p : (2 : Int) * (4 * 4) = 32 := rfl
        rw [h1c, Int.mul_one, h77, h2c, h4c, h32c, h32p]
        have hpoly := int_regime3_gap_poly u (d : Int)
        have hrhs : 17 * ((d : Int) * 32 * ((d : Int) * 4)) = 17 * (d : Int) * (128 * (d : Int)) := by
          calc 17 * ((d : Int) * 32 * ((d : Int) * 4))
              = 17 * (d : Int) * ((32 * 4) * (d : Int)) := by
                  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          _ = 17 * (d : Int) * (128 * (d : Int)) := rfl
        rw [hpoly, hrhs]
        have h8u : 8 * u - 15 * (d : Int) ≤ 17 * (d : Int) := by
          have h1 : 8 * u ≤ 8 * (4 * (d : Int)) := Int.mul_le_mul_of_nonneg_left hle4 (by decide)
          have h32d : 8 * (4 * (d : Int)) = 32 * (d : Int) := by rw [← Int.mul_assoc]; rfl
          rw [h32d] at h1
          have hsub := Int.add_le_add h1 (Int.le_refl (-(15 * (d : Int))))
          rw [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg, ← Int.sub_mul] at hsub
          have h32_15 : (32 : Int) - 15 = 17 := rfl
          rw [h32_15] at hsub
          exact hsub
        exact Int.mul_le_mul_of_nonneg_right h8u (Int.mul_nonneg (by decide) hdNN)
      else
        -- Regime 4: u > 4d => r2 = 4 - u/d < 0 => S_2(u/d, 2) = (2u - 6d)/d > 2, contradiction
        exfalso
        have huGt4 : 4 * (d : Int) < u := Int.not_le.mp hle4
        unfold quadReflectedScore2 quadFyGap quadOptX quadPsi quadPsiConj fyGap
               ratSub ratAdd ratMul ratScaleInt ratZero ratLe at hin
        simp only [hneg, hle2, ↓reduceIte, Nat.one_mul, Int.one_mul, Nat.mul_one] at hin
        have h1c : ((1 : Nat) : Int) = 1 := rfl
        have h4uNeg : (4 : Int) * (d : Int) - u < 0 := Int.sub_neg_of_lt huGt4
        simp only [h1c, Int.mul_one, h4uNeg, ↓reduceIte, Int.natCast_mul,
                   Int.zero_mul, Int.zero_add] at hin
        have h2c : ((2 : Nat) : Int) = 2 := rfl
        simp only [h2c, Int.one_mul] at hin
        have hlhs : 2 * 2 * (d : Int) - (4 * (d : Int) - u) * 2 * 2 = 4 * u - 12 * (d : Int) := by
          have h4d : (2 : Int) * 2 * (d : Int) = 4 * (d : Int) := rfl
          have h22 : (4 * (d : Int) - u) * 2 * 2 = (4 * (d : Int) - u) * 4 := by
            rw [Int.mul_assoc]; rfl
          rw [h4d, h22, Int.sub_mul]
          have h16 : 4 * (d : Int) * 4 = 16 * (d : Int) := by
            calc 4 * (d : Int) * 4 = (4 * 4) * (d : Int) := by simp only [Int.mul_left_comm, Int.mul_comm]
            _ = 16 * (d : Int) := rfl
          rw [h16, @Int.sub_eq_add_neg (16 * (d : Int)), @Int.sub_eq_add_neg (4 * (d : Int)),
              Int.neg_add, Int.neg_neg]
          have h416 : 4 * (d : Int) + (-(16 * (d : Int)) + u * 4) = 4 * u + -(12 * (d : Int)) := by
            rw [Int.mul_comm u 4, ← Int.add_assoc, Int.add_comm (4 * (d : Int) + -(16 * (d : Int)))]
            congr 1
            rw [← Int.sub_eq_add_neg, ← Int.sub_mul]
            have hnum : (4 : Int) - 16 = -12 := rfl
            rw [hnum, Int.neg_mul]
          rw [h416, ← Int.sub_eq_add_neg]
        have hrhs : 2 * (2 * (d : Int)) = 4 * (d : Int) := by rw [← Int.mul_assoc]; rfl
        rw [hlhs, hrhs] at hin
        have h4u_gt : 4 * (d : Int) < 4 * u - 12 * (d : Int) := by
          have h1 : 4 * (4 * (d : Int)) < 4 * u := by
            have hp := Int.mul_pos (by decide : (0 : Int) < 4) (Int.sub_pos.mpr huGt4)
            rw [Int.mul_sub] at hp
            exact Int.sub_pos.mp hp
          have h16 : 4 * (4 * (d : Int)) = 16 * (d : Int) := by rw [← Int.mul_assoc]; rfl
          rw [h16] at h1
          have hsub := Int.add_lt_add_right h1 (-(12 * (d : Int)))
          rw [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg, ← Int.sub_mul] at hsub
          have h16_12 : (16 : Int) - 12 = 4 := rfl
          rw [h16_12] at hsub
          exact hsub
        exact Int.not_le.mpr h4u_gt hin

/-- Theorem 12: Exact integer finite-sample split-conformal coverage bound with 0 float rounding drift. -/
theorem split_conformal_finite_sample_coverage_bound (n k alphaNum alphaDen : Nat)
    (h : splitConformalCoverageOk n k alphaNum alphaDen = true) :
    1 ≤ n ∧
    1 ≤ alphaDen ∧
    alphaNum ≤ alphaDen ∧
    k ≤ n ∧
    (n + 1 - k) * alphaDen ≥ (n + 1) * (alphaDen - alphaNum) ∧
    k * alphaDen ≤ (n + 1) * alphaNum ∧
    ratLe ⟨((alphaDen - alphaNum : Nat) : Int), alphaDen⟩
          ⟨((n + 1 - k : Nat) : Int), n + 1⟩ := by
  unfold splitConformalCoverageOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hn : 1 ≤ n := of_decide_eq_true h.1.1.1.1
  have had : 1 ≤ alphaDen := of_decide_eq_true h.1.1.1.2
  have han : alphaNum ≤ alphaDen := of_decide_eq_true h.1.1.2
  have hk : k ≤ n := of_decide_eq_true h.1.2
  have hcov : (n + 1 - k) * alphaDen ≥ (n + 1) * (alphaDen - alphaNum) := of_decide_eq_true h.2
  have hmiscov : k * alphaDen ≤ (n + 1) * alphaNum := by
    have hk1 : k ≤ n + 1 := Nat.le_trans hk (Nat.le_succ n)
    have h1 : (n + 1 - k) * alphaDen + k * alphaDen = (n + 1) * alphaDen := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hk1]
    have h2 : (n + 1) * (alphaDen - alphaNum) + (n + 1) * alphaNum = (n + 1) * alphaDen := by
      rw [← Nat.mul_add, Nat.sub_add_cancel han]
    have hle : (n + 1) * (alphaDen - alphaNum) + k * alphaDen ≤
               (n + 1) * (alphaDen - alphaNum) + (n + 1) * alphaNum := by
      calc (n + 1) * (alphaDen - alphaNum) + k * alphaDen
          ≤ (n + 1 - k) * alphaDen + k * alphaDen := Nat.add_le_add_right hcov _
      _ = (n + 1) * alphaDen := h1
      _ = (n + 1) * (alphaDen - alphaNum) + (n + 1) * alphaNum := h2.symm
    exact Nat.le_of_add_le_add_left hle
  have hrat : ratLe ⟨((alphaDen - alphaNum : Nat) : Int), alphaDen⟩
                    ⟨((n + 1 - k : Nat) : Int), n + 1⟩ := by
    unfold ratLe
    have hcomm : (alphaDen - alphaNum) * (n + 1) ≤ (n + 1 - k) * alphaDen := by
      rw [Nat.mul_comm]; exact hcov
    have hInt := Int.ofNat_le.mpr hcomm
    simpa only [Int.natCast_mul] using hInt
  exact ⟨hn, had, han, hk, hcov, hmiscov, hrat⟩

/-- Theorem 13: Monotonicity in tail violation count `k`: fewer violations preserve conformal coverage. -/
theorem split_conformal_monotone_in_k (n k1 k2 alphaNum alphaDen : Nat)
    (hle : k1 ≤ k2) (h : splitConformalCoverageOk n k2 alphaNum alphaDen = true) :
    splitConformalCoverageOk n k1 alphaNum alphaDen = true := by
  have hs := split_conformal_finite_sample_coverage_bound n k2 alphaNum alphaDen h
  unfold splitConformalCoverageOk
  have hk1 : k1 ≤ n := Nat.le_trans hle hs.2.2.2.1
  have hsub : n + 1 - k2 ≤ n + 1 - k1 := Nat.sub_le_sub_left hle (n + 1)
  have hmul : (n + 1 - k2) * alphaDen ≤ (n + 1 - k1) * alphaDen := Nat.mul_le_mul_right _ hsub
  have hcov : (n + 1) * (alphaDen - alphaNum) ≤ (n + 1 - k1) * alphaDen :=
    Nat.le_trans hs.2.2.2.2.1 hmul
  simp [hs.1, hs.2.1, hs.2.2.1, hk1, hcov]

/-- Theorem 14: Exact rejection of excess tail violations (`k / (n + 1) > alpha`). -/
theorem split_conformal_rejects_excess_tail (n k alphaNum alphaDen : Nat)
    (_hk : k ≤ n) (_han : alphaNum ≤ alphaDen)
    (hexcess : (n + 1) * alphaNum < k * alphaDen) :
    splitConformalCoverageOk n k alphaNum alphaDen = false := by
  cases h : splitConformalCoverageOk n k alphaNum alphaDen with
  | false => rfl
  | true =>
    have hs := split_conformal_finite_sample_coverage_bound n k alphaNum alphaDen h
    exact False.elim (Nat.not_le.mpr hexcess hs.2.2.2.2.2.1)

/-! ## Part C: Constructive Zero-Axiom Non-Vacuity Inhabitants (`[]`, 4 Theorems) -/

/-- Theorem 15: Zero-axiom (`[]`) valid GAR round inhabitant with exact zero-sum coupling `60 + 40 = 100`. -/
theorem nonvac_gar_admissible_round :
    garRoundAdmissible validGarRound = true ∧
    garRoundSafe validGarRound = true ∧
    garProverMastery validGarRound = 60 ∧
    garComposerReward validGarRound = 40 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 16: Zero-axiom (`[]`) valid GAR task fusion inhabitant (`2 + 3 = 5 > max 2 3`). -/
theorem nonvac_gar_fused_task :
    taskValid (fuseTasks validGarTask1 validGarTask2 201) = true ∧
    (fuseTasks validGarTask1 validGarTask2 201).difficulty = 5 :=
  ⟨rfl, rfl⟩

/-- Theorem 17: Zero-axiom (`[]`) valid Reflected FY 3-gap inhabitant (`theta=1, thetaHat=2, lam=2, score=3/2`). -/
theorem nonvac_reflected_fy_instance :
    reflectedFyCalibrated validFyInstance ⟨2, 1⟩ = true ∧
    ratEqB (reflectedFyScore validFyInstance) (reflectedFyGap3 validFyInstance) = true ∧
    ratEqB (reflectedFyScore validFyInstance) ⟨3, 2⟩ = true :=
  ⟨rfl, rfl, rfl⟩

/-- Theorem 18: Zero-axiom (`[]`) split-conformal calibration boundary inhabitant (`18/20 >= 90%`, `9/10 < 95%`). -/
theorem nonvac_split_conformal_calibrated :
    splitConformalCoverageOk 19 2 1 10 = true ∧
    splitConformalCoverageOk 9 1 1 20 = false :=
  ⟨rfl, rfl⟩

/-! ## Part D: Constructive Zero-Axiom Mutant Disproofs (`m01..m04`, `[]`, 4 Theorems) -/

/-- Theorem 19 (M01): Disproves granting prover mastery credit on `sorryDetected`. -/
theorem disproof_m01_gar_credit_on_sorry :
    garProverMastery m01SorryWitness = 0 ∧
    buggyGarProverMasteryM01 m01SorryWitness = 50 ∧
    ¬ (∀ r : GarRound, r.verdict = .sorryDetected → buggyGarProverMasteryM01 r = 0) :=
  ⟨rfl, rfl, fun h => by
    have h0 : buggyGarProverMasteryM01 m01SorryWitness = 0 := h m01SorryWitness rfl
    exact Nat.noConfusion h0⟩

/-- Theorem 20 (M02): Disproves dropping the `[0, maxReward]` upper reward clamp. -/
theorem disproof_m02_gar_unclamped_reward :
    garProverMastery m02OverflowWitness = 100 ∧
    buggyGarProverMasteryM02 m02OverflowWitness = 250 ∧
    ¬ (∀ r : GarRound, buggyGarProverMasteryM02 r ≤ r.maxReward) :=
  ⟨rfl, rfl, fun h => by
    have hle : buggyGarProverMasteryM02 m02OverflowWitness ≤ m02OverflowWitness.maxReward :=
      h m02OverflowWitness
    exact absurd hle (by decide)⟩

/-- Theorem 21 (M03): Disproves dropping `fyReflectionTerm` from the 3-gap reflected FY decomposition. -/
theorem disproof_m03_rfy_dropped_reflection :
    ratEqB (reflectedFyScore m03ReflectionWitness) (reflectedFyGap3 m03ReflectionWitness) = true ∧
    ratEqB (reflectedFyScore m03ReflectionWitness) (buggyReflectedFyGap3M03 m03ReflectionWitness) = false ∧
    ¬ (∀ inst : FyInstance,
        ratEqB (reflectedFyScore inst) (reflectedFyGap3 inst) = true →
        ratEqB (reflectedFyScore inst) (buggyReflectedFyGap3M03 inst) = true) :=
  ⟨rfl, rfl, fun h => by
    have htrue := h m03ReflectionWitness rfl
    exact Bool.noConfusion htrue⟩

/-- Theorem 22 (M04): Disproves weakening finite-sample split-conformal `(n + 1)` down to `n`. -/
theorem disproof_m04_split_conformal_weakened_denom :
    splitConformalCoverageOk 9 1 1 20 = false ∧
    buggySplitConformalM04 9 1 1 20 = true ∧
    ¬ (∀ n k aN aD : Nat,
        buggySplitConformalM04 n k aN aD = true →
        splitConformalCoverageOk n k aN aD = true) :=
  ⟨rfl, rfl, fun h => by
    have htrue := h 9 1 1 20 rfl
    exact Bool.noConfusion htrue⟩

end ProofDojo.GarReflectedFy
