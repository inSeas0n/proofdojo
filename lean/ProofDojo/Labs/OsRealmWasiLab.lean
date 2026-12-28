/-
  ProofDojo.Labs.OsRealmWasiLab — Lab 7 (OS Pillar, VeriEpoch):
  Hardware Confidential Computing Realm Attestation (ARM CCA / Intel TDX RIM/REM)
  + WASI 16-Bit Transitive Capability Attenuation (Non-Ambient Authority).
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}.
  Palomar Kernel #6 Isolation: ZERO `def`/`structure` in this file; all statement definitions
  reside strictly in Tier-1 `ProofDojo.Spec.{SecuritySpec,HoistedSpec}`.
-/
import ProofDojo.Spec.SecuritySpec
import ProofDojo.Spec.HoistedSpec

namespace ProofDojo.Labs.OsRealmWasi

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

private theorem nat_beq_self : ∀ (n : Nat), Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_self n

private theorem mod2_cases (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by
  have hlt : n % 2 < 2 := Nat.mod_lt n Nat.zero_lt_two
  cases h : n % 2 with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ m =>
      rw [h] at hlt
      exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 m) hlt)

private theorem bit_mul_lt_two (a b : Nat) : (a % 2) * (b % 2) < 2 := by
  cases mod2_cases a with
  | inl ha => rw [ha, Nat.zero_mul]; exact Nat.zero_lt_two
  | inr ha =>
    cases mod2_cases b with
    | inl hb => rw [hb, Nat.mul_zero]; exact Nat.zero_lt_two
    | inr hb => rw [ha, hb]; exact Nat.lt_succ_self 1

private theorem andBits_mod2 (d a b : Nat) :
    andBits (d + 1) a b % 2 = (a % 2) * (b % 2) := by
  change ((a % 2) * (b % 2) + 2 * andBits d (a / 2) (b / 2)) % 2 = (a % 2) * (b % 2)
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bit_mul_lt_two a b)]

private theorem andBits_div2 (d a b : Nat) :
    andBits (d + 1) a b / 2 = andBits d (a / 2) (b / 2) := by
  change ((a % 2) * (b % 2) + 2 * andBits d (a / 2) (b / 2)) / 2 = andBits d (a / 2) (b / 2)
  rw [Nat.add_mul_div_left _ _ Nat.zero_lt_two, Nat.div_eq_of_lt (bit_mul_lt_two a b), Nat.zero_add]

/-- Constructive `d`-bit bitwise AND is commutative. -/
theorem andBits_comm : ∀ (d a b : Nat), andBits d a b = andBits d b a
  | 0, _, _ => rfl
  | d + 1, a, b => by
    simp only [andBits, Nat.mul_comm (a % 2) (b % 2), andBits_comm d (a / 2) (b / 2)]

/-- Constructive `d`-bit bitwise AND is associative. -/
theorem andBits_assoc : ∀ (d a b c : Nat),
    andBits d (andBits d a b) c = andBits d a (andBits d b c)
  | 0, _, _, _ => rfl
  | d + 1, a, b, c => by
    change ((andBits (d + 1) a b % 2) * (c % 2)) + 2 * andBits d (andBits (d + 1) a b / 2) (c / 2) =
           ((a % 2) * (andBits (d + 1) b c % 2)) + 2 * andBits d (a / 2) (andBits (d + 1) b c / 2)
    rw [andBits_mod2, andBits_div2, andBits_mod2, andBits_div2, Nat.mul_assoc,
        andBits_assoc d (a / 2) (b / 2) (c / 2)]

/-- Attenuated child capability bits are absorbed by parent bits (`(a &&& b) &&& a = a &&& b`). -/
theorem andBits_absorb_left : ∀ (d a b : Nat),
    andBits d (andBits d a b) a = andBits d a b
  | 0, _, _ => rfl
  | d + 1, a, b => by
    change ((andBits (d + 1) a b % 2) * (a % 2)) + 2 * andBits d (andBits (d + 1) a b / 2) (a / 2) =
           ((a % 2) * (b % 2)) + 2 * andBits d (a / 2) (b / 2)
    rw [andBits_mod2, andBits_div2, andBits_absorb_left d (a / 2) (b / 2)]
    cases mod2_cases a with
    | inl ha => rw [ha, Nat.zero_mul, Nat.mul_zero]
    | inr ha => rw [ha, Nat.one_mul, Nat.mul_one]

/-- Attenuating `a` by `b` never introduces any bit absent from `a` (`andNotBits d (a &&& b) a = 0`). -/
theorem andNotBits_of_andBits_zero : ∀ (d a b : Nat),
    andNotBits d (andBits d a b) a = 0
  | 0, _, _ => rfl
  | d + 1, a, b => by
    change ((andBits (d + 1) a b % 2) * (1 - a % 2)) + 2 * andNotBits d (andBits (d + 1) a b / 2) (a / 2) = 0
    rw [andBits_mod2, andBits_div2, andNotBits_of_andBits_zero d (a / 2) (b / 2)]
    cases mod2_cases a with
    | inl ha => rw [ha, Nat.zero_mul, Nat.zero_mul]
    | inr ha => rw [ha, Nat.sub_self, Nat.mul_zero]

/-- WASI 16-bit capability attenuation always produces a subset of the parent capabilities. -/
theorem wasiCapAttenuate_subset_parent (capParent capMask : Nat) :
    wasiCapSubset (wasiCapAttenuate capParent capMask) capParent = true := by
  unfold wasiCapSubset wasiCapAttenuate
  rw [andBits_absorb_left 16 capParent capMask]
  exact nat_beq_self _

/-- Transitive two-hop WASI component linking remains a strict subset of the root parent. -/
theorem wasiCapAttenuate_transitive_subset (capParent capMask1 capMask2 : Nat) :
    wasiCapSubset (wasiCapAttenuate (wasiCapAttenuate capParent capMask1) capMask2) capParent = true := by
  unfold wasiCapSubset wasiCapAttenuate
  rw [andBits_assoc 16 capParent capMask1 capMask2]
  rw [andBits_absorb_left 16 capParent (andBits 16 capMask1 capMask2)]
  exact nat_beq_self _

/-- Passing `realmWasiAdmit` implies Tier-1 `RealmWasiIsolationSpec` (RIM/REM, debug-off, 0 aliases, exact WASI attenuation, 0 ambient FDs). -/
theorem realmWasi_admit_implies_isolation (r : RealmWasiState)
    (h : realmWasiAdmit r = true) :
    RealmWasiIsolationSpec r.rimMatches r.remChainValid r.debugDisabled
      r.hostAliasCount r.wasiGranted (wasiCapAttenuate r.wasiParent r.wasiRequested)
      r.ambientFdCount := by
  unfold realmWasiAdmit at h
  have ⟨h1, hAmb⟩ := bool_and_elim h
  have ⟨h2, _⟩ := bool_and_elim h1
  have ⟨h3, hGrant⟩ := bool_and_elim h2
  have ⟨h4, hAlias⟩ := bool_and_elim h3
  have ⟨h5, hDbg⟩ := bool_and_elim h4
  have ⟨hRim, hRem⟩ := bool_and_elim h5
  exact ⟨hRim, hRem, hDbg, Nat.eq_of_beq_eq_true hAlias, Nat.eq_of_beq_eq_true hGrant, Nat.eq_of_beq_eq_true hAmb⟩

/-- Any Realm with hardware debug enabled (`debugDisabled = false`) is unconditionally rejected. -/
theorem realmWasi_rejects_debug_enabled (r : RealmWasiState)
    (h : r.debugDisabled = false) : realmWasiAdmit r = false := by
  unfold realmWasiAdmit
  rw [h, bool_and_false_right]
  rfl

/-- Any Realm exposing untrusted host page aliases (`hostAliasCount > 0`) is rejected. -/
theorem realmWasi_rejects_host_alias (r : RealmWasiState)
    (h : 0 < r.hostAliasCount) : realmWasiAdmit r = false := by
  unfold realmWasiAdmit
  rw [nat_beq_false_of_pos r.hostAliasCount h, bool_and_false_right]
  rfl

/-- Any WASI component carrying ambient host file descriptors (`ambientFdCount > 0`) is rejected. -/
theorem realmWasi_rejects_ambient_fd (r : RealmWasiState)
    (h : 0 < r.ambientFdCount) : realmWasiAdmit r = false := by
  unfold realmWasiAdmit
  rw [nat_beq_false_of_pos r.ambientFdCount h, bool_and_false_right]

end ProofDojo.Labs.OsRealmWasi
