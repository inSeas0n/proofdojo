/-
  ProofDojo.Labs.CertMpcCdtLab — Lab 10 (OS x Cryptography x Decentralized, Wave 92 CertKernelMPC):
    1. OS: seL4 Capability Derivation Tree (CDT) non-amplifying mint & transitive subtree revocation
       (0 dangling aliases) + Linux `memfd_seal` (`0xF`) immutability.
    2. Cryptography: `F_{M_61}` SPDZ Beaver-triple multiplication & global-MAC forgery detection
       (`(alpha * delta) % M61 ≠ 0`).
    3. Decentralized: `FormalEcon` (`arXiv:2612.23709`) VCG Clarke-Pivot DSIC & Individual Rationality.
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}.
  Palomar Kernel #6 Isolation: ZERO `def`/`structure` in this file; all statement definitions
  reside strictly in Tier-1 `ProofDojo.Spec.{SecuritySpec,HoistedSpec}`.
-/
import ProofDojo.Spec.SecuritySpec
import ProofDojo.Spec.HoistedSpec
import ProofDojo.Labs.OsRealmWasiLab

namespace ProofDojo.Labs.CertMpcCdt

open ProofDojo.Spec
open ProofDojo.Labs.OsRealmWasi

-- =============================================================================
-- Private Pure-Constructive Helpers (0 Classical.choice, 0 Quot.sound)
-- =============================================================================

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem nat_beq_self : ∀ (n : Nat), Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_self n

private theorem nat_beq_false_of_ne {a b : Nat} (hne : a ≠ b) : Nat.beq a b = false := by
  cases h : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (hne (Nat.eq_of_beq_eq_true h))

private theorem nat_ble_true_of_le : ∀ (a b : Nat), a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => nat_ble_true_of_le a b (Nat.le_of_succ_le_succ h)

private theorem nat_lt_of_ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  cases Nat.lt_or_ge b a with
  | inl hlt => exact hlt
  | inr hge => rw [nat_ble_true_of_le a b hge] at h; cases h

private theorem decide_elim {P : Prop} [inst : Decidable P] (h : decide P = true) : P := by
  cases inst with
  | isTrue hp => exact hp
  | isFalse _ => cases h

private theorem list_all_map_intro {α β : Type} (f : α → β) (p : β → Bool) :
    ∀ (xs : List α), (∀ x, p (f x) = true) → (xs.map f).all p = true
  | [], _ => rfl
  | hd :: tl, h => by
    change (p (f hd) && (tl.map f).all p) = true
    rw [h hd]
    exact list_all_map_intro f p tl h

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

private theorem bit_mul_le_left (a b : Nat) : (a % 2) * (b % 2) ≤ a % 2 := by
  cases mod2_cases b with
  | inl hb => rw [hb, Nat.mul_zero]; exact Nat.zero_le _
  | inr hb => rw [hb, Nat.mul_one]; exact Nat.le_refl _

private theorem nat_decomp2 (n : Nat) : n = n % 2 + 2 * (n / 2) := by
  have h := Nat.div_add_mod n 2
  rw [Nat.add_comm] at h
  exact h.symm

private theorem andBits_le_left : ∀ (d a b : Nat), andBits d a b ≤ a
  | 0, _, _ => Nat.zero_le _
  | d + 1, a, b => by
    unfold andBits
    have h1 : (a % 2) * (b % 2) ≤ a % 2 := bit_mul_le_left a b
    have h2 : 2 * andBits d (a / 2) (b / 2) ≤ 2 * (a / 2) :=
      Nat.mul_le_mul_left 2 (andBits_le_left d (a / 2) (b / 2))
    have h3 : (a % 2) * (b % 2) + 2 * andBits d (a / 2) (b / 2) ≤ a % 2 + 2 * (a / 2) :=
      Nat.add_le_add h1 h2
    rw [← nat_decomp2 a] at h3
    exact h3

private theorem int_ofNat_sub_nonneg (a b : Nat) (h : b ≤ a) : (0 : Int) ≤ (a : Int) - (b : Int) := by
  have hle : (b : Int) ≤ (a : Int) := Int.ofNat_le.mpr h
  have h1 : (b : Int) + -(b : Int) ≤ (a : Int) + -(b : Int) := Int.add_le_add_right hle (-(b : Int))
  rw [Int.add_right_neg] at h1
  exact h1

private theorem int_ofNat_sub_nonpos (a b : Nat) (h : a ≤ b) : (a : Int) - (b : Int) ≤ (0 : Int) := by
  have hle : (a : Int) ≤ (b : Int) := Int.ofNat_le.mpr h
  have h1 : (a : Int) + -(b : Int) ≤ (b : Int) + -(b : Int) := Int.add_le_add_right hle (-(b : Int))
  rw [Int.add_right_neg] at h1
  exact h1

private theorem findNode_map_kill (nodes : List CdtNode) (pred : CdtNode → Bool) (cid : Nat) :
    findNode (nodes.map (fun n => if pred n then { n with alive := false } else n)) cid =
    (findNode nodes cid).map (fun n => if pred n then { n with alive := false } else n) := by
  induction nodes with
  | nil => rfl
  | cons n rest ih =>
    change findNode ((if pred n then { n with alive := false } else n) ::
        rest.map (fun m => if pred m then { m with alive := false } else m)) cid =
      (if Nat.beq n.id cid then some n else findNode rest cid).map
        (fun m => if pred m then { m with alive := false } else m)
    cases hp : pred n with
    | true =>
      change (if Nat.beq n.id cid then some { n with alive := false }
        else findNode (rest.map (fun m => if pred m then { m with alive := false } else m)) cid) =
        (if Nat.beq n.id cid then some n else findNode rest cid).map
          (fun m => if pred m then { m with alive := false } else m)
      cases hid : Nat.beq n.id cid with
      | true =>
        change some { n with alive := false } = some (if pred n then { n with alive := false } else n)
        rw [hp]; rfl
      | false =>
        change findNode (rest.map (fun m => if pred m then { m with alive := false } else m)) cid =
          (findNode rest cid).map (fun m => if pred m then { m with alive := false } else m)
        exact ih
    | false =>
      change (if Nat.beq n.id cid then some n
        else findNode (rest.map (fun m => if pred m then { m with alive := false } else m)) cid) =
        (if Nat.beq n.id cid then some n else findNode rest cid).map
          (fun m => if pred m then { m with alive := false } else m)
      cases hid : Nat.beq n.id cid with
      | true =>
        change some n = some (if pred n then { n with alive := false } else n)
        rw [hp]; rfl
      | false =>
        change findNode (rest.map (fun m => if pred m then { m with alive := false } else m)) cid =
          (findNode rest cid).map (fun m => if pred m then { m with alive := false } else m)
        exact ih

private theorem isAncestorFuel_map_kill (fuel : Nat) (nodes : List CdtNode)
    (pred : CdtNode → Bool) (anc cur : Nat) :
    isAncestorFuel fuel (nodes.map (fun n => if pred n then { n with alive := false } else n)) anc cur =
    isAncestorFuel fuel nodes anc cur := by
  induction fuel generalizing cur with
  | zero => rfl
  | succ f ih =>
    unfold isAncestorFuel
    cases heq : Nat.beq anc cur with
    | true => rfl
    | false =>
      change (match findNode (nodes.map (fun n => if pred n then { n with alive := false } else n)) cur with
        | none => false
        | some node =>
          if Nat.beq node.parentId node.id then false
          else isAncestorFuel f (nodes.map (fun n => if pred n then { n with alive := false } else n)) anc node.parentId) =
        (match findNode nodes cur with
        | none => false
        | some node =>
          if Nat.beq node.parentId node.id then false
          else isAncestorFuel f nodes anc node.parentId)
      rw [findNode_map_kill]
      cases hfind : findNode nodes cur with
      | none => rfl
      | some node =>
        dsimp only [Option.map]
        cases hp : pred node with
        | true =>
          simp only [ite_true]
          cases hroot : Nat.beq node.parentId node.id with
          | true => rfl
          | false => exact ih node.parentId
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases hroot : Nat.beq node.parentId node.id with
          | true => rfl
          | false => exact ih node.parentId

private theorem add_modSub_cancel_general (p x a : Nat) (hp : 0 < p) :
    (a + modSub p x a) % p = x % p := by
  unfold modSub
  have ham : a % p < p := Nat.mod_lt a hp
  have h1 : (a + (x + (p - a % p)) % p) % p = (a % p + (x + (p - a % p))) % p := by
    calc
      (a + (x + (p - a % p)) % p) % p
          = (a % p + ((x + (p - a % p)) % p) % p) % p := Nat.add_mod _ _ _
      _ = ((a % p) % p + (x + (p - a % p)) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
      _ = (a % p + (x + (p - a % p))) % p := (Nat.add_mod _ _ _).symm
  rw [h1]
  have hre : a % p + (x + (p - a % p)) = x + (a % p + (p - a % p)) := by
    rw [← Nat.add_assoc, Nat.add_comm (a % p) x, Nat.add_assoc]
  rw [hre, Nat.add_sub_of_le (Nat.le_of_lt ham), Nat.add_mod_right]

-- =============================================================================
-- Part 1: OS — seL4 CDT Non-Amplifying Mint, Transitive Revocation & memfd_seal 0xF
-- =============================================================================

/-- Attenuating parent capability rights by any mask yields a strict bitwise subset of parent rights. -/
theorem cdtMint_non_amplifying (parentRights mask : Nat) :
    rightsSubset (cdtMintRights parentRights mask) parentRights = true := by
  unfold rightsSubset cdtMintRights
  rw [OsRealmWasi.andBits_absorb_left 16 parentRights mask]
  exact nat_beq_self _

/-- Transitive two-hop seL4 CDT minting never amplifies authority beyond the root parent capability. -/
theorem cdtMint_transitive_non_amplifying (parentRights mask1 mask2 : Nat) :
    rightsSubset (cdtMintRights (cdtMintRights parentRights mask1) mask2) parentRights = true := by
  unfold rightsSubset cdtMintRights
  rw [OsRealmWasi.andBits_assoc 16 parentRights mask1 mask2]
  rw [OsRealmWasi.andBits_absorb_left 16 parentRights (andBits 16 mask1 mask2)]
  exact nat_beq_self _

/-- Transitive CDT subtree revocation preserves the table length. -/
theorem cdtRevoke_preserves_length (nodes : List CdtNode) (targetId : Nat) :
    (cdtRevoke nodes targetId).length = nodes.length := by
  unfold cdtRevoke
  exact List.length_map _

/-- Transitive seL4 CDT subtree revocation guarantees zero dangling live aliases in `targetId`'s subtree. -/
theorem cdtRevoke_zero_dangling (nodes : List CdtNode) (targetId : Nat) :
    cdtNoDanglingAliases (cdtRevoke nodes targetId) targetId = true := by
  unfold cdtNoDanglingAliases cdtRevoke
  rw [List.length_map]
  let pred : CdtNode → Bool := fun m => isAncestorFuel nodes.length nodes targetId m.id
  let kill : CdtNode → CdtNode := fun m => if pred m then { m with alive := false } else m
  let check : CdtNode → Bool := fun m => !(isAncestorFuel nodes.length (nodes.map kill) targetId m.id) || !m.alive
  change (nodes.map kill).all check = true
  apply list_all_map_intro kill check nodes
  intro n
  have hInv : isAncestorFuel nodes.length (nodes.map kill) targetId n.id = pred n :=
    isAncestorFuel_map_kill nodes.length nodes pred targetId n.id
  cases hAnc : pred n with
  | false =>
    change (!(isAncestorFuel nodes.length (nodes.map kill) targetId (kill n).id) || !(kill n).alive) = true
    have hkill : kill n = n := by
      change (if pred n then { n with alive := false } else n) = n
      rw [hAnc]; rfl
    rw [hkill, hInv, hAnc]
    rfl
  | true =>
    change (!(isAncestorFuel nodes.length (nodes.map kill) targetId (kill n).id) || !(kill n).alive) = true
    have hkill : kill n = { n with alive := false } := by
      change (if pred n then { n with alive := false } else n) = { n with alive := false }
      rw [hAnc]; rfl
    rw [hkill]
    change (!(isAncestorFuel nodes.length (nodes.map kill) targetId n.id) || !false) = true
    cases (isAncestorFuel nodes.length (nodes.map kill) targetId n.id) <;> rfl

/-- Full `0xF` Linux `memfd_seal` mask unconditionally blocks `write()` and writable `mmap`. -/
theorem memfdSealsComplete_blocks_write (mask : Nat)
    (h : memfdSealsComplete mask = true) :
    memfdWritePermitted mask = false := by
  unfold memfdSealsComplete F_SEAL_IMMUTABLE_ALL at h
  unfold memfdWritePermitted
  have hEq : andBits 16 mask 15 = 15 := Nat.eq_of_beq_eq_true h
  have h8 : andBits 16 mask 8 = 8 := by
    have h15_8 : andBits 16 15 8 = 8 := rfl
    calc
      andBits 16 mask 8 = andBits 16 mask (andBits 16 15 8) := by rw [h15_8]
      _ = andBits 16 (andBits 16 mask 15) 8 := (OsRealmWasi.andBits_assoc 16 mask 15 8).symm
      _ = andBits 16 15 8 := by rw [hEq]
      _ = 8 := h15_8
  rw [h8]
  rfl

/-- Full `0xF` Linux `memfd_seal` mask unconditionally blocks `ftruncate()` shrink/grow. -/
theorem memfdSealsComplete_blocks_resize (mask : Nat)
    (h : memfdSealsComplete mask = true) :
    memfdResizePermitted mask = false := by
  unfold memfdSealsComplete F_SEAL_IMMUTABLE_ALL at h
  unfold memfdResizePermitted
  have hEq : andBits 16 mask 15 = 15 := Nat.eq_of_beq_eq_true h
  have h2 : andBits 16 mask 2 = 2 := by
    have h15_2 : andBits 16 15 2 = 2 := rfl
    calc
      andBits 16 mask 2 = andBits 16 mask (andBits 16 15 2) := by rw [h15_2]
      _ = andBits 16 (andBits 16 mask 15) 2 := (OsRealmWasi.andBits_assoc 16 mask 15 2).symm
      _ = andBits 16 15 2 := by rw [hEq]
      _ = 2 := h15_2
  rw [h2]
  rfl

/-- Full `0xF` Linux `memfd_seal` mask unconditionally blocks further `F_ADD_SEALS` mutations. -/
theorem memfdSealsComplete_blocks_reseal (mask : Nat)
    (h : memfdSealsComplete mask = true) :
    memfdResealPermitted mask = false := by
  unfold memfdSealsComplete F_SEAL_IMMUTABLE_ALL at h
  unfold memfdResealPermitted
  have hEq : andBits 16 mask 15 = 15 := Nat.eq_of_beq_eq_true h
  have h1 : andBits 16 mask 1 = 1 := by
    have h15_1 : andBits 16 15 1 = 1 := rfl
    calc
      andBits 16 mask 1 = andBits 16 mask (andBits 16 15 1) := by rw [h15_1]
      _ = andBits 16 (andBits 16 mask 15) 1 := (OsRealmWasi.andBits_assoc 16 mask 15 1).symm
      _ = andBits 16 15 1 := by rw [hEq]
      _ = 1 := h15_1
  rw [h1]
  rfl

/-- Admitting a `memfd` code page enforces simultaneous write, resize, and reseal immutability. -/
theorem memfdCodePageAdmit_implies_immutable
    (allowSeal : Bool) (sealMask payloadLen maxLen : Nat)
    (h : memfdCodePageAdmit allowSeal sealMask payloadLen maxLen = true) :
    memfdWritePermitted sealMask = false ∧
    memfdResizePermitted sealMask = false ∧
    memfdResealPermitted sealMask = false := by
  unfold memfdCodePageAdmit at h
  have ⟨h1, _⟩ := bool_and_elim h
  have ⟨h2, _⟩ := bool_and_elim h1
  have ⟨_, hSeals⟩ := bool_and_elim h2
  exact ⟨memfdSealsComplete_blocks_write sealMask hSeals,
         memfdSealsComplete_blocks_resize sealMask hSeals,
         memfdSealsComplete_blocks_reseal sealMask hSeals⟩

/-- Any seal mask `< 15` (`0xF`) is unconditionally rejected by `memfdCodePageAdmit`. -/
theorem memfdCodePageAdmit_rejects_unsealed
    (allowSeal : Bool) (sealMask payloadLen maxLen : Nat)
    (hlt : sealMask < 15) :
    memfdCodePageAdmit allowSeal sealMask payloadLen maxLen = false := by
  unfold memfdCodePageAdmit memfdSealsComplete F_SEAL_IMMUTABLE_ALL
  have hle : andBits 16 sealMask 15 ≤ sealMask := andBits_le_left 16 sealMask 15
  have hlt15 : andBits 16 sealMask 15 < 15 := Nat.lt_of_le_of_lt hle hlt
  have hne : Nat.beq (andBits 16 sealMask 15) 15 = false :=
    nat_beq_false_of_ne (Nat.ne_of_lt hlt15)
  rw [hne]
  cases allowSeal <;> rfl

/-- Passing `certMpcOsAdmit` implies Tier-1 `CdtMemfdSpec`. -/
theorem certMpcOsAdmit_sound (s : CertMpcCdtState)
    (h : certMpcOsAdmit s = true) :
    CdtMemfdSpec s.allowSeal s.payloadLen s.maxLen
      (memfdWritePermitted s.sealMask)
      (memfdResizePermitted s.sealMask)
      (memfdResealPermitted s.sealMask)
      (rightsSubset s.claimedChildRights s.parentRights)
      (cdtNoDanglingAliases (cdtRevoke s.cdtNodes s.revokeTarget) s.revokeTarget) := by
  unfold certMpcOsAdmit at h
  have ⟨h1, hNoDang⟩ := bool_and_elim h
  have ⟨h2, hSub⟩ := bool_and_elim h1
  have ⟨hMemfd, _⟩ := bool_and_elim h2
  have hImm := memfdCodePageAdmit_implies_immutable s.allowSeal s.sealMask s.payloadLen s.maxLen hMemfd
  unfold memfdCodePageAdmit at hMemfd
  have ⟨hm1, hMax⟩ := bool_and_elim hMemfd
  have ⟨hm2, hPos⟩ := bool_and_elim hm1
  have ⟨hAllow, _⟩ := bool_and_elim hm2
  exact ⟨hAllow, Nat.le_of_ble_eq_true hPos, Nat.le_of_ble_eq_true hMax,
         hImm.1, hImm.2.1, hImm.2.2, hSub, hNoDang⟩

-- =============================================================================
-- Part 2: Cryptography — F_{M_61} SPDZ Beaver-Triple Multiplication & Global-MAC
-- =============================================================================

/-- Exact Mersenne prime identity `M_61 = 2^61 - 1`. -/
theorem m61_eq_pow61_sub1 : M61 = 2 ^ 61 - 1 := by
  decide

/-- Modular Beaver-triple multiplication over any modulus `p > 0` reproduces `(x * y) % p` exactly. -/
theorem beaver_triple_mod_sound (p a b c x y : Nat)
    (hp : 0 < p) (hc : c % p = (a * b) % p) :
    beaverEvalMod p a b c x y = (x * y) % p := by
  unfold beaverEvalMod
  let d := modSub p x a
  let e := modSub p y b
  change (c + d * b + e * a + d * e) % p = (x * y) % p
  have hx : (a + d) % p = x % p := add_modSub_cancel_general p x a hp
  have hy : (b + e) % p = y % p := add_modSub_cancel_general p y b hp
  have hprod : ((a + d) * (b + e)) % p = (x * y) % p := by
    rw [Nat.mul_mod, hx, hy, ← Nat.mul_mod]
  have hexpand : (a + d) * (b + e) = a * b + d * b + e * a + d * e := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm a e]
    rw [Nat.add_assoc (a * b) (e * a) (d * b + d * e),
        ← Nat.add_assoc (e * a) (d * b) (d * e),
        Nat.add_comm (e * a) (d * b),
        Nat.add_assoc (d * b) (e * a) (d * e),
        ← Nat.add_assoc (a * b) (d * b) (e * a + d * e),
        ← Nat.add_assoc (a * b + d * b) (e * a) (d * e)]
  rw [hexpand] at hprod
  have hstep : (c + d * b + e * a + d * e) % p = (a * b + d * b + e * a + d * e) % p := by
    have hassoc1 : c + d * b + e * a + d * e = c + (d * b + e * a + d * e) := by
      rw [Nat.add_assoc c (d * b) (e * a), Nat.add_assoc c (d * b + e * a) (d * e)]
    have hassoc2 : a * b + d * b + e * a + d * e = a * b + (d * b + e * a + d * e) := by
      rw [Nat.add_assoc (a * b) (d * b) (e * a), Nat.add_assoc (a * b) (d * b + e * a) (d * e)]
    rw [hassoc1, hassoc2, Nat.add_mod, hc, ← Nat.add_mod]
  rw [hstep, hprod]

/-- Instantiation of Beaver-triple soundness over the 61-bit Mersenne prime field `F_{M_61}`. -/
theorem beaver_triple_m61_sound (a b c x y : Nat)
    (hc : c % M61 = (a * b) % M61) :
    beaverEvalMod M61 a b c x y = (x * y) % M61 :=
  beaver_triple_mod_sound M61 a b c x y (by decide) hc

/-- Global-MAC non-zero forgery syndrome: any unit MAC key `alpha` and non-zero error `0 < delta < p`
    satisfies `(alpha * delta) % p ≠ 0`. -/
theorem spdz_mac_forgery_nonzero
    (p alpha alphaInv delta : Nat)
    (hunit : (alpha * alphaInv) % p = 1)
    (hdelta_pos : 0 < delta)
    (hdelta_lt : delta < p) :
    (alpha * delta) % p ≠ 0 := by
  intro hzero
  have h1 : (alpha * delta * alphaInv) % p = 0 := by
    rw [Nat.mul_mod, hzero, Nat.zero_mul, Nat.zero_mod]
  have h2 : (alpha * delta * alphaInv) % p = delta := by
    have hcomm : alpha * delta * alphaInv = delta * (alpha * alphaInv) := by
      rw [Nat.mul_comm alpha delta, Nat.mul_assoc]
    rw [hcomm, Nat.mul_mod, hunit, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hdelta_lt]
  rw [h2] at h1
  exact Nat.ne_of_gt hdelta_pos h1

/-- Instantiation of SPDZ global-MAC forgery non-zero syndrome over `F_{M_61}`. -/
theorem spdz_mac_m61_forgery_nonzero
    (alpha alphaInv delta : Nat)
    (hunit : (alpha * alphaInv) % M61 = 1)
    (hdelta_pos : 0 < delta)
    (hdelta_lt : delta < M61) :
    (alpha * delta) % M61 ≠ 0 :=
  spdz_mac_forgery_nonzero M61 alpha alphaInv delta hunit hdelta_pos hdelta_lt

/-- SPDZ global-MAC forgery detection: any additive tampering `delta ∈ (0, p)` strictly changes the MAC. -/
theorem spdz_mac_forgery_detected
    (p alpha alphaInv x delta : Nat)
    (hp : 1 < p)
    (hunit : (alpha * alphaInv) % p = 1)
    (hdelta_pos : 0 < delta)
    (hdelta_lt : delta < p) :
    (alpha * ((x + delta) % p)) % p ≠ (alpha * x) % p := by
  intro hEq
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  have hL : (alpha * ((x + delta) % p)) % p = ((alpha * x) % p + (alpha * delta) % p) % p := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]
  rw [hL] at hEq
  have hu : (alpha * x) % p < p := Nat.mod_lt (alpha * x) hp0
  have hv : (alpha * delta) % p < p := Nat.mod_lt (alpha * delta) hp0
  have hv0 : (alpha * delta) % p = 0 := by
    generalize (alpha * x) % p = u at hu hEq
    generalize (alpha * delta) % p = v at hv hEq
    cases Nat.lt_or_ge (u + v) p with
    | inl hlt =>
      rw [Nat.mod_eq_of_lt hlt] at hEq
      have h0 : u + v = u + 0 := by rw [Nat.add_zero]; exact hEq
      exact Nat.add_left_cancel h0
    | inr hge =>
      have hlt2 : u + v - p < p := by
        have hlt_pp : u + v < p + p := Nat.add_lt_add hu hv
        exact Nat.sub_lt_left_of_lt_add hge hlt_pp
      have hsub : (u + v) % p = u + v - p := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      rw [hsub] at hEq
      have hsum : u + v = u + p := by
        have hback := Nat.sub_add_cancel hge
        rw [hEq] at hback
        exact hback.symm
      have hvp : v = p := Nat.add_left_cancel hsum
      rw [hvp] at hv
      exact False.elim (Nat.lt_irrefl p hv)
  exact spdz_mac_forgery_nonzero p alpha alphaInv delta hunit hdelta_pos hdelta_lt hv0

/-- Honest SPDZ openings unconditionally pass `spdzMacCheck`. -/
theorem spdz_mac_honest_accepts (p alpha openedVal : Nat) :
    spdzMacCheck p alpha openedVal ((alpha * openedVal) % p) = true := by
  unfold spdzMacCheck
  rw [Nat.mod_mod]
  exact nat_beq_self _

/-- Passing `certMpcCryptoAdmit` implies Tier-1 `SpdzM61Spec`. -/
theorem certMpcCryptoAdmit_sound (s : CertMpcCdtState)
    (h : certMpcCryptoAdmit s = true) :
    SpdzM61Spec M61 s.a s.b s.c s.x s.y s.alpha s.openedVal s.openedMac
      (beaverEvalMod M61 s.a s.b s.c s.x s.y) := by
  unfold certMpcCryptoAdmit spdzMacCheck at h
  have ⟨h1, hMac⟩ := bool_and_elim h
  have ⟨hTriple, hBeav⟩ := bool_and_elim h1
  exact ⟨Nat.eq_of_beq_eq_true hTriple, Nat.eq_of_beq_eq_true hBeav, Nat.eq_of_beq_eq_true hMac⟩

-- =============================================================================
-- Part 3: Decentralized — FormalEcon (arXiv:2612.23709) VCG Clarke-Pivot DSIC & IR
-- =============================================================================

/-- FormalEcon VCG Clarke-Pivot DSIC: truthful bidding maximizes exact integer utility
    over any alternative bid `altBid`. -/
theorem vcg_clarke_pivot_dsic (trueVal altBid wOtherOut wOtherIn : Nat)
    (hle : wOtherIn ≤ wOtherOut) :
    vcgUtilityInt trueVal altBid wOtherOut wOtherIn ≤
    vcgUtilityInt trueVal trueVal wOtherOut wOtherIn := by
  unfold vcgUtilityInt vcgWins vcgExternality
  cases hT : Nat.ble wOtherOut (trueVal + wOtherIn) with
  | true =>
    have hT' : wOtherOut ≤ trueVal + wOtherIn := Nat.le_of_ble_eq_true hT
    have hExtLe : wOtherOut - wOtherIn ≤ trueVal := Nat.sub_le_of_le_add hT'
    cases hA : Nat.ble wOtherOut (altBid + wOtherIn) with
    | true => exact Int.le_refl _
    | false => exact int_ofNat_sub_nonneg trueVal (wOtherOut - wOtherIn) hExtLe
  | false =>
    have hLt : trueVal + wOtherIn < wOtherOut := nat_lt_of_ble_false hT
    have hLe : trueVal ≤ wOtherOut - wOtherIn := by
      have h1 : trueVal + wOtherIn ≤ wOtherOut := Nat.le_of_lt hLt
      have h2 : trueVal + wOtherIn - wOtherIn ≤ wOtherOut - wOtherIn :=
        Nat.sub_le_sub_right h1 wOtherIn
      rw [Nat.add_sub_cancel] at h2
      exact h2
    have _ := hle
    cases hA : Nat.ble wOtherOut (altBid + wOtherIn) with
    | true => exact int_ofNat_sub_nonpos trueVal (wOtherOut - wOtherIn) hLe
    | false => exact Int.le_refl 0

/-- FormalEcon VCG Clarke-Pivot Individual Rationality (IR): truthful bidding yields non-negative utility. -/
theorem vcg_clarke_pivot_ir (trueVal wOtherOut wOtherIn : Nat) :
    (0 : Int) ≤ vcgUtilityInt trueVal trueVal wOtherOut wOtherIn := by
  unfold vcgUtilityInt vcgWins vcgExternality
  cases hT : Nat.ble wOtherOut (trueVal + wOtherIn) with
  | true =>
    have hT' : wOtherOut ≤ trueVal + wOtherIn := Nat.le_of_ble_eq_true hT
    have hExtLe : wOtherOut - wOtherIn ≤ trueVal := Nat.sub_le_of_le_add hT'
    exact int_ofNat_sub_nonneg trueVal (wOtherOut - wOtherIn) hExtLe
  | false => exact Int.le_refl 0

/-- A winning VCG agent never pays more than their declared bid. -/
theorem vcg_payment_bounded_by_bid (bid wOtherOut wOtherIn : Nat)
    (hw : vcgWins bid wOtherOut wOtherIn = true) :
    vcgPayment bid wOtherOut wOtherIn ≤ bid := by
  unfold vcgPayment vcgExternality
  rw [hw]
  unfold vcgWins at hw
  exact Nat.sub_le_of_le_add (Nat.le_of_ble_eq_true hw)

/-- Passing `certMpcVcgAdmit` implies Tier-1 `VcgDsicSpec`. -/
theorem certMpcVcgAdmit_sound (s : CertMpcCdtState)
    (h : certMpcVcgAdmit s = true) :
    VcgDsicSpec s.wOtherIn s.wOtherOut
      (vcgUtilityInt s.trueVal s.trueVal s.wOtherOut s.wOtherIn)
      (vcgUtilityInt s.trueVal s.altBid s.wOtherOut s.wOtherIn) := by
  unfold certMpcVcgAdmit at h
  have ⟨h1, hIr⟩ := bool_and_elim h
  have ⟨hExt, hDsic⟩ := bool_and_elim h1
  exact ⟨Nat.le_of_ble_eq_true hExt, decide_elim hDsic, decide_elim hIr⟩

/-- Master Lab 10 composition theorem: passing `certMpcCdtAdmit` simultaneously certifies
    OS seL4 CDT + `memfd_seal` `0xF`, Crypto `F_{M_61}` SPDZ Beaver/MAC, and Decentralized VCG DSIC/IR. -/
theorem certMpcCdtAdmit_sound (s : CertMpcCdtState)
    (h : certMpcCdtAdmit s = true) :
    CdtMemfdSpec s.allowSeal s.payloadLen s.maxLen
      (memfdWritePermitted s.sealMask)
      (memfdResizePermitted s.sealMask)
      (memfdResealPermitted s.sealMask)
      (rightsSubset s.claimedChildRights s.parentRights)
      (cdtNoDanglingAliases (cdtRevoke s.cdtNodes s.revokeTarget) s.revokeTarget) ∧
    SpdzM61Spec M61 s.a s.b s.c s.x s.y s.alpha s.openedVal s.openedMac
      (beaverEvalMod M61 s.a s.b s.c s.x s.y) ∧
    VcgDsicSpec s.wOtherIn s.wOtherOut
      (vcgUtilityInt s.trueVal s.trueVal s.wOtherOut s.wOtherIn)
      (vcgUtilityInt s.trueVal s.altBid s.wOtherOut s.wOtherIn) := by
  unfold certMpcCdtAdmit at h
  have ⟨h1, hVcg⟩ := bool_and_elim h
  have ⟨hOs, hCrypto⟩ := bool_and_elim h1
  exact ⟨certMpcOsAdmit_sound s hOs, certMpcCryptoAdmit_sound s hCrypto, certMpcVcgAdmit_sound s hVcg⟩

-- =============================================================================
-- Part 4: Fail-Closed Rejection Theorems (Unsealed memfd, Forged MAC, Inverted VCG)
-- =============================================================================

private theorem bool_and_false_right : ∀ (a : Bool), (a && false) = false
  | true => rfl
  | false => rfl

/-- Any state with `sealMask < 15` (missing `0xF` immutability seal bits) is rejected by `certMpcOsAdmit`. -/
theorem certMpcOsAdmit_rejects_unsealed (s : CertMpcCdtState) (hlt : s.sealMask < 15) :
    certMpcOsAdmit s = false := by
  unfold certMpcOsAdmit
  rw [memfdCodePageAdmit_rejects_unsealed s.allowSeal s.sealMask s.payloadLen s.maxLen hlt]
  rfl

/-- Any state with `allowSeal = false` (`MFD_ALLOW_SEALING` absent) is rejected by `certMpcOsAdmit`. -/
theorem certMpcOsAdmit_rejects_no_allow_seal (s : CertMpcCdtState) (h : s.allowSeal = false) :
    certMpcOsAdmit s = false := by
  unfold certMpcOsAdmit memfdCodePageAdmit
  rw [h]
  rfl

/-- Any state whose `openedMac % M61 ≠ (alpha * openedVal) % M61` is rejected by `certMpcCryptoAdmit`. -/
theorem certMpcCryptoAdmit_rejects_forged_mac (s : CertMpcCdtState)
    (hneq : (s.alpha * s.openedVal) % M61 ≠ s.openedMac % M61) :
    certMpcCryptoAdmit s = false := by
  unfold certMpcCryptoAdmit spdzMacCheck
  rw [nat_beq_false_of_ne hneq, bool_and_false_right]

/-- Any state with inverted VCG externality (`wOtherOut < wOtherIn`) is rejected by `certMpcVcgAdmit`. -/
theorem certMpcVcgAdmit_rejects_inverted_ext (s : CertMpcCdtState)
    (hlt : s.wOtherOut < s.wOtherIn) :
    certMpcVcgAdmit s = false := by
  unfold certMpcVcgAdmit
  have hbf : Nat.ble s.wOtherIn s.wOtherOut = false := by
    cases hb : Nat.ble s.wOtherIn s.wOtherOut with
    | false => rfl
    | true => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hb) hlt)
  rw [hbf]
  rfl

/-- Combined Lab 10 gate unconditionally rejects any unsealed (`sealMask < 15`) code page. -/
theorem certMpcCdtAdmit_rejects_unsealed (s : CertMpcCdtState) (hlt : s.sealMask < 15) :
    certMpcCdtAdmit s = false := by
  unfold certMpcCdtAdmit
  rw [certMpcOsAdmit_rejects_unsealed s hlt]
  rfl

/-- Combined Lab 10 gate unconditionally rejects any forged `F_{M_61}` SPDZ global MAC. -/
theorem certMpcCdtAdmit_rejects_forged_mac (s : CertMpcCdtState)
    (hneq : (s.alpha * s.openedVal) % M61 ≠ s.openedMac % M61) :
    certMpcCdtAdmit s = false := by
  unfold certMpcCdtAdmit
  rw [certMpcCryptoAdmit_rejects_forged_mac s hneq, bool_and_false_right]
  rfl

end ProofDojo.Labs.CertMpcCdt
