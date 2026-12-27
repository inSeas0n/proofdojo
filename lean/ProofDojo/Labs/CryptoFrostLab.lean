/-
  ProofDojo.Labs.CryptoFrostLab — Cryptography x Decentralized Pillar: RFC 9591 FROST Threshold Schnorr
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 sorryAx).
-/
import ProofDojo.Spec.SecuritySpec

namespace ProofDojo.Labs.CryptoFrost

open ProofDojo.Spec

/-- Single-use FROST signing nonce lifecycle (RFC 9591 Sec. 5.2). -/
inductive NonceState where
  | fresh
  | consumed
  | zeroized
  deriving Repr, DecidableEq

/-- Transitioning a nonce during Round 2 signing: strictly accepts ONLY `fresh`, yields `zeroized`. -/
def consumeNonce : NonceState → Option NonceState
  | .fresh => some .zeroized
  | .consumed => none
  | .zeroized => none

/-- Partial share verification input `(signerId, shareValid)`. -/
structure PartialShare where
  signerId : Nat
  valid : Bool
  deriving Repr, DecidableEq

/-- Identifiable abort scanner: returns the first invalid signer ID, or `none` if all valid. -/
def findInvalidSigner : List PartialShare → Option Nat
  | [] => none
  | s :: rest => if s.valid then findInvalidSigner rest else some s.signerId

/-- Checks whether a list of signer IDs has no duplicate entries. -/
def allDistinctIds : List Nat → Bool
  | [] => true
  | x :: xs => (!xs.contains x) && allDistinctIds xs

/-- Clean RFC 9591 FROST aggregate gate. -/
def frostAggregateSafe (t n : Nat) (shares : List PartialShare)
    (bindingBound : Bool) (nonce : NonceState) : Bool :=
  let ids := shares.map PartialShare.signerId
  let distinctOk := allDistinctIds ids
  let sharesOk := (findInvalidSigner shares).isNone
  let nonceOk := (consumeNonce nonce).isSome
  decide (1 ≤ t) && decide (t ≤ n) && decide (t ≤ shares.length) &&
  distinctOk && bindingBound && nonceOk && sharesOk

/-- Soundness: `consumeNonce` strictly blocks reuse of `consumed` or `zeroized` nonces. -/
theorem consumeNonce_requires_fresh (ns next : NonceState)
    (h : consumeNonce ns = some next) : ns = .fresh ∧ next = .zeroized := by
  cases ns with
  | fresh =>
    simp [consumeNonce] at h
    exact ⟨rfl, h.symm⟩
  | consumed => simp [consumeNonce] at h
  | zeroized => simp [consumeNonce] at h

/-- Soundness: `findInvalidSigner = none` proves every partial share is valid. -/
theorem findInvalidSigner_none_all_valid :
    ∀ (shares : List PartialShare),
      findInvalidSigner shares = none → ∀ s, s ∈ shares → s.valid = true
  | [], _, _, hs => by cases hs
  | s :: rest, h, x, hx => by
    unfold findInvalidSigner at h
    cases hv : s.valid with
    | false =>
      rw [hv] at h
      simp at h
    | true =>
      rw [hv] at h
      simp at h
      cases hx with
      | head => exact hv
      | tail _ hmem => exact findInvalidSigner_none_all_valid rest h x hmem

/-- Soundness: identifiable abort locates a concrete invalid culprit whenever any share is bad. -/
theorem findInvalidSigner_some_is_invalid :
    ∀ (shares : List PartialShare) (cid : Nat),
      findInvalidSigner shares = some cid →
      ∃ s, s ∈ shares ∧ s.signerId = cid ∧ s.valid = false
  | [], _, h => by simp [findInvalidSigner] at h
  | s :: rest, cid, h => by
    unfold findInvalidSigner at h
    cases hv : s.valid with
    | false =>
      rw [hv] at h
      simp at h
      exact ⟨s, List.Mem.head rest, h, hv⟩
    | true =>
      rw [hv] at h
      simp at h
      obtain ⟨s', hmem, hid, hbad⟩ := findInvalidSigner_some_is_invalid rest cid h
      exact ⟨s', List.Mem.tail s hmem, hid, hbad⟩

/-- Soundness: passing `frostAggregateSafe` implies Tier-1 `FrostSignSafe`. -/
theorem frostAggregateSafe_sound (t n : Nat) (shares : List PartialShare)
    (bindingBound : Bool) (nonce : NonceState)
    (h : frostAggregateSafe t n shares bindingBound nonce = true) :
    FrostSignSafe t n shares.length bindingBound (nonce == .fresh)
      (findInvalidSigner shares).isNone := by
  unfold frostAggregateSafe at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨ht1, htn⟩, hlen⟩, _hdist⟩, hbind⟩, hnonce⟩, hshares⟩ := h
  have hfresh : (nonce == .fresh) = true := by
    cases nonce with
    | fresh => rfl
    | consumed => simp [consumeNonce] at hnonce
    | zeroized => simp [consumeNonce] at hnonce
  exact ⟨of_decide_eq_true ht1, of_decide_eq_true htn, of_decide_eq_true hlen,
         hbind, hfresh, hshares⟩

end ProofDojo.Labs.CryptoFrost
