/-
  ProofDojo.Labs.OsEbpfAlu32Lab — OS x Open Source x Teaching Pillar:
  Linux eBPF Verifier 32-Bit Subregister ALU32 Bounds Refinement vs Signed/Unsigned Wraparound.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, 0 sorryAx, <= {propext}).
-/
import ProofDojo.Spec.SecuritySpec

namespace ProofDojo.Labs.OsEbpfAlu32

open ProofDojo.Spec

def s32MinLimit : Int := -2147483648
def s32MaxLimit : Int := 2147483647
def s32MaxNat : Nat := 2147483647

/-- Abstract 32-bit Linux eBPF subregister bounds (`u32_min/max`, `s32_min/max`). -/
structure RegBounds32 where
  u32Min : Nat
  u32Max : Nat
  s32Min : Int
  s32Max : Int
  deriving Repr, DecidableEq

/-- Concrete 32-bit unsigned value `v` lies within both unsigned and signed verifier bounds. -/
def RegBounds32.Contains (b : RegBounds32) (v : Nat) : Prop :=
  v ≤ u32MaxLimit ∧
  b.u32Min ≤ v ∧ v ≤ b.u32Max ∧
  b.s32Min ≤ u32ToS32 v ∧ u32ToS32 v ≤ b.s32Max

/-- Exact 32-bit ALU32 wrapping addition `(v + k) mod 2^32` for 32-bit operands. -/
def alu32AddWrap (v k : Nat) : Nat :=
  if v + k < u32Mod then v + k else (v + k) - u32Mod

/-- Well-formedness of tracked 32-bit unsigned and signed register intervals. -/
def ebpfBoundsWellFormed (b : RegBounds32) : Bool :=
  decide (b.u32Min ≤ b.u32Max) &&
  decide (b.u32Max ≤ u32MaxLimit) &&
  decide (s32MinLimit ≤ b.s32Min) &&
  decide (b.s32Min ≤ b.s32Max) &&
  decide (b.s32Max ≤ s32MaxLimit)

/-- Sound branch refinement for `BPF_JSGE w, 0`: clamps `s32Min >= 0` and `u32Max <= 2^31 - 1`. -/
def refineSignedNonNeg (b : RegBounds32) : RegBounds32 :=
  { u32Min := b.u32Min
    u32Max := if b.u32Max ≤ s32MaxNat then b.u32Max else s32MaxNat
    s32Min := if (0 : Int) ≤ b.s32Min then b.s32Min else 0
    s32Max := b.s32Max }

/-- Clean Linux eBPF ALU32 memory-offset bounds-check verifier:
    enforces interval well-formedness, non-negative signed floor (`0 ≤ s32Min`),
    sign-bit-clear unsigned ceiling (`u32Max < 2^31`), signed/unsigned consistency,
    zero 32-bit wraparound (`u32Max + addImm ≤ 2^32 - 1`), and strict buffer bounds. -/
def ebpfAlu32AccessSafe (b : RegBounds32) (addImm bufLen : Nat) : Bool :=
  ebpfBoundsWellFormed b &&
  decide ((0 : Int) ≤ b.s32Min) &&
  decide (b.u32Max < u32SignBit) &&
  decide ((b.u32Max : Int) ≤ b.s32Max) &&
  decide (b.u32Max + addImm ≤ u32MaxLimit) &&
  decide (b.u32Max + addImm < bufLen)

/-- Classic CVE-class ALU32 sign-extension confusion bug (`H4`):
    checks only `s32Max + addImm < bufLen`, ignoring negative signed values (`u32 >= 2^31`)
    and unsigned 32-bit wraparound. -/
def buggyEbpfAlu32AccessSafe (b : RegBounds32) (addImm bufLen : Nat) : Bool :=
  ebpfBoundsWellFormed b &&
  decide (b.s32Max + (addImm : Int) < (bufLen : Int))

/-- Concrete CVE-class sign-extension witness: `v = 0xFFFFFFFF = 4294967295`, `s32 = -1`, `bufLen = 64`. -/
def cveAlu32SignBounds : RegBounds32 :=
  ⟨4294967295, 4294967295, -1, -1⟩

/-- Below `2^31`, two's-complement `u32ToS32` coincides identically with `(v : Int)`. -/
theorem u32ToS32_nonneg_of_lt_signBit (v : Nat) (hv : v < u32SignBit) :
    u32ToS32 v = (v : Int) := by
  unfold u32ToS32
  simp [hv]

/-- At or above `2^31` within `u32`, `u32ToS32 v` is strictly negative (`< 0`). -/
theorem u32ToS32_neg_of_ge_signBit (v : Nat)
    (hlo : u32SignBit ≤ v) (hhi : v ≤ u32MaxLimit) :
    u32ToS32 v < (0 : Int) := by
  unfold u32ToS32
  have hnotlt : ¬ v < u32SignBit := Nat.not_lt.mpr hlo
  simp only [hnotlt, ↓reduceIte]
  have hvlt : v < u32Mod := Nat.lt_of_le_of_lt hhi (by decide : u32MaxLimit < u32Mod)
  have hltInt : (v : Int) < (u32Mod : Int) := Int.ofNat_lt.mpr hvlt
  exact Int.sub_neg_of_lt hltInt

/-- Conversely, a non-negative `u32ToS32 v` forces `v < 2^31` (sign bit is strictly zero). -/
theorem lt_signBit_of_u32ToS32_nonneg (v : Nat)
    (hhi : v ≤ u32MaxLimit) (hnn : (0 : Int) ≤ u32ToS32 v) :
    v < u32SignBit := by
  cases Nat.lt_or_ge v u32SignBit with
  | inl hlt => exact hlt
  | inr hge =>
    have hneg : u32ToS32 v < (0 : Int) := u32ToS32_neg_of_ge_signBit v hge hhi
    exact False.elim ((Int.not_le.mpr hneg) hnn)

/-- Soundness of `BPF_JSGE w, 0` subregister refinement: every concrete value passing
    `0 <= u32ToS32 v` remains enclosed in `refineSignedNonNeg b` with `v < 2^31`. -/
theorem refineSignedNonNeg_sound (b : RegBounds32) (v : Nat)
    (hc : b.Contains v) (hnn : (0 : Int) ≤ u32ToS32 v) :
    (refineSignedNonNeg b).Contains v ∧ v < u32SignBit := by
  have hvlt : v < u32SignBit := lt_signBit_of_u32ToS32_nonneg v hc.1 hnn
  have hvle : v ≤ s32MaxNat := Nat.le_of_lt_succ hvlt
  refine ⟨⟨hc.1, hc.2.1, ?_, ?_, hc.2.2.2.2⟩, hvlt⟩
  · unfold refineSignedNonNeg
    dsimp only
    split
    · exact hc.2.2.1
    · exact hvle
  · unfold refineSignedNonNeg
    dsimp only
    split
    · exact hc.2.2.2.1
    · exact hnn

/-- Absence of 32-bit wraparound: if `v + k ≤ u32MaxLimit`, `alu32AddWrap` equals exact `v + k`. -/
theorem alu32AddWrap_no_wrap (v k : Nat) (h : v + k ≤ u32MaxLimit) :
    alu32AddWrap v k = v + k := by
  unfold alu32AddWrap
  have hlt : v + k < u32Mod := Nat.lt_of_le_of_lt h (by decide : u32MaxLimit < u32Mod)
  simp [hlt]

/-- Soundness: passing `ebpfAlu32AccessSafe` implies Tier-1 `EbpfAlu32AccessSpec`. -/
theorem ebpfAlu32AccessSafe_sound (b : RegBounds32) (addImm bufLen : Nat)
    (h : ebpfAlu32AccessSafe b addImm bufLen = true) :
    EbpfAlu32AccessSpec b.u32Min b.u32Max b.s32Min b.s32Max addImm bufLen := by
  unfold ebpfAlu32AccessSafe ebpfBoundsWellFormed at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨huMinMax, _huLim⟩, _hsMinLim⟩, hsMinMax⟩, _hsMaxLim⟩, hsNN⟩, huSign⟩, huLeS⟩, hNoWrap⟩, hBuf⟩ := h
  exact ⟨
    of_decide_eq_true huMinMax,
    of_decide_eq_true huSign,
    of_decide_eq_true hsNN,
    of_decide_eq_true hsMinMax,
    of_decide_eq_true huLeS,
    of_decide_eq_true hNoWrap,
    of_decide_eq_true hBuf
  ⟩

/-- End-to-end concrete memory-safety theorem: every concrete 32-bit register value `v`
    admitted by `ebpfAlu32AccessSafe` avoids 32-bit wraparound, stays strictly `< bufLen`,
    and suffers zero signed/unsigned sign-bit confusion (`u32ToS32 v = v`). -/
theorem ebpfAlu32AccessSafe_concrete_in_bounds (b : RegBounds32) (addImm bufLen v : Nat)
    (h : ebpfAlu32AccessSafe b addImm bufLen = true)
    (hv : b.Contains v) :
    alu32AddWrap v addImm = v + addImm ∧
    alu32AddWrap v addImm < bufLen ∧
    u32ToS32 v = (v : Int) := by
  have hs := ebpfAlu32AccessSafe_sound b addImm bufLen h
  have hvleMax : v ≤ b.u32Max := hv.2.2.1
  have hsumLe : v + addImm ≤ b.u32Max + addImm := Nat.add_le_add_right hvleMax addImm
  have hnoWrap : v + addImm ≤ u32MaxLimit := Nat.le_trans hsumLe hs.2.2.2.2.2.1
  have hwrapEq : alu32AddWrap v addImm = v + addImm := alu32AddWrap_no_wrap v addImm hnoWrap
  have hinBuf : v + addImm < bufLen := Nat.lt_of_le_of_lt hsumLe hs.2.2.2.2.2.2
  have hvSign : v < u32SignBit := Nat.lt_of_le_of_lt hvleMax hs.2.1
  refine ⟨hwrapEq, ?_, u32ToS32_nonneg_of_lt_signBit v hvSign⟩
  rw [hwrapEq]
  exact hinBuf

/-- Constructive CVE-class counterexample: `v = 0xFFFFFFFF` (`s32 = -1`) satisfies the
    buggy verifier's signed upper-bound check (`-1 < 64`) yet accesses OOB (`4294967295 >= 64`),
    while clean `ebpfAlu32AccessSafe` rejects it. -/
theorem ebpf_alu32_sign_confusion_counterexample :
    cveAlu32SignBounds.Contains 4294967295 ∧
    u32ToS32 4294967295 = -1 ∧
    ¬ (alu32AddWrap 4294967295 0 < 64) ∧
    buggyEbpfAlu32AccessSafe cveAlu32SignBounds 0 64 = true ∧
    ebpfAlu32AccessSafe cveAlu32SignBounds 0 64 = false := by
  refine ⟨?_, rfl, ?_, rfl, rfl⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide

/-- Formal disproof of the CVE-class buggy ALU32 verifier (`buggyEbpfAlu32AccessSafe` is unsound). -/
theorem ebpf_alu32_sign_confusion_disproof :
    ¬ (∀ (b : RegBounds32) (addImm bufLen v : Nat),
        buggyEbpfAlu32AccessSafe b addImm bufLen = true →
        b.Contains v →
        alu32AddWrap v addImm < bufLen) := by
  intro hall
  have hcex := ebpf_alu32_sign_confusion_counterexample
  exact hcex.2.2.1 (hall cveAlu32SignBounds 0 64 4294967295 hcex.2.2.2.1 hcex.1)

end ProofDojo.Labs.OsEbpfAlu32
