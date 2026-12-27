/-
  ProofDojo.Spec.SecuritySpec — Tier-1 Trusted Security & Pedagogical Specification
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 Classical.choice, <= {propext}).
  Anti-Goodhart Dual-TCB: strictly <= 5.0% of project-owned LOC (ex-vendor).
-/
namespace ProofDojo.Spec

/-- T1-Pedagogy: Mastery award requires kernel proof, BugInjection catch, and retention floor. -/
def MasteryGateSpec (proofOk bugCaught : Bool) (retBps minRetBps : Nat) : Prop :=
  proofOk = true ∧ bugCaught = true ∧ retBps ≥ minRetBps

/-- Pure structural `n / 2` and `n % 2 == 1` (0 Classical.choice, 0 Quot.sound, 0 propext). -/
def capDiv2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => capDiv2 n + 1

def capMod2 : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => capMod2 n

/-- Pure structural bit test `(m >> i) & 1 == 1` (zero axioms `[]`). -/
def capHasBit : Nat → Nat → Bool
  | m, 0 => capMod2 m
  | m, i + 1 => capHasBit (capDiv2 m) i

/-- T1-OS (Linux Landlock LSM): Child domain never grants any access bit absent from parent. -/
def LandlockNoEscalation (parent child : Nat) : Prop :=
  ∀ i : Nat, capHasBit child i = true → capHasBit parent i = true

/-- T1-Crypto (RFC 9591 FROST): Valid aggregate requires threshold, binding, fresh nonce, all shares ok. -/
def FrostSignSafe (t n distinct : Nat) (bindingOk freshNonce allSharesOk : Bool) : Prop :=
  1 ≤ t ∧ t ≤ n ∧ t ≤ distinct ∧ bindingOk = true ∧ freshNonce = true ∧ allSharesOk = true

/-- T1-Decentralized (RFC 9420 MLS TreeKEM): Verified UpdatePath enforces epoch+1, parent-hash, FS & PCS. -/
def MlsCommitSafe (e0 e1 nLeaves nodeIdx : Nat)
    (parentHashOk oldErased freshEntropy singleCommit : Bool) : Prop :=
  1 ≤ nLeaves ∧ nodeIdx < 2 * nLeaves - 1 ∧ e1 = e0 + 1 ∧
  parentHashOk = true ∧ oldErased = true ∧ freshEntropy = true ∧ singleCommit = true

end ProofDojo.Spec
