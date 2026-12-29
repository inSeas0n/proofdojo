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

/-- Exact 32-bit unsigned/signed boundary constants & two's-complement `u32 -> s32` map. -/
def u32MaxLimit : Nat := 4294967295
def u32SignBit : Nat := 2147483648
def u32Mod : Nat := 4294967296

def u32ToS32 (v : Nat) : Int :=
  if v < u32SignBit then (v : Int) else (v : Int) - (u32Mod : Int)

/-- T1-OS (Linux eBPF ALU32): Sound 32-bit subregister bounds preclude wraparound & sign-confusion OOB. -/
def EbpfAlu32AccessSpec (u32Min u32Max : Nat) (s32Min s32Max : Int) (addImm bufLen : Nat) : Prop :=
  u32Min ≤ u32Max ∧ u32Max < u32SignBit ∧
  (0 : Int) ≤ s32Min ∧ s32Min ≤ s32Max ∧ (u32Max : Int) ≤ s32Max ∧
  u32Max + addImm ≤ u32MaxLimit ∧ u32Max + addImm < bufLen

/-- T1-Decentralized (BFT 3f+1 Quorum): `n >= 3f+1` and `q1 + q2 > n + f` guarantee honest overlap. -/
def BftQuorumIntersectionSpec (n f q1 q2 : Nat) : Prop :=
  3 * f + 1 ≤ n ∧ q1 ≤ n ∧ q2 ≤ n ∧ n + f < q1 + q2

/-- T1-OS (Confidential Realm + WASI): Attested RIM/REM, debug-off, 0 host aliases, attenuated WASI, 0 ambient FDs. -/
def RealmWasiIsolationSpec (rimOk remOk dbgOff : Bool) (hostAliases granted expectedCap ambientFds : Nat) : Prop :=
  rimOk = true ∧ remOk = true ∧ dbgOff = true ∧ hostAliases = 0 ∧ granted = expectedCap ∧ ambientFds = 0

/-- T1-Decentralized (C2SP + PeerDAS): Quorum `n + f < 2t`, RFC 6962 `0x00`/`0x01`, append-only, `s >= 16`. -/
def C2spPeerDasSpec (n f t cosigs leafP nodeP prevSz nextSz : Nat)
    (consOk : Bool) (dataCols withheld samples : Nat) : Prop :=
  4 ≤ n ∧ n + f < 2 * t ∧ t ≤ cosigs ∧ leafP = 0 ∧ nodeP = 1 ∧
  prevSz ≤ nextSz ∧ consOk = true ∧ withheld ≤ dataCols ∧ 16 ≤ samples

/-- T1-Learning (Anytime-Valid e-Process RLVR): Verifier-backed, mutant-killed, K6-clean, wealth >= scale * invAlpha. -/
def RlvrEProcessSpec (verOk mutOk k6Ok : Bool) (scale invAlpha wealthNext : Nat) : Prop :=
  verOk = true ∧ mutOk = true ∧ k6Ok = true ∧ 1 ≤ scale ∧ 20 ≤ invAlpha ∧ scale * invAlpha ≤ wealthNext

/-- T1-Teaching (Q-Matrix DAG + Rasch ZPD): Acyclic DAG, 0 missing prereqs, ZPD band, repaired, no leak. -/
def TeachingZpdSpec (dagOk : Bool) (missingPrereqs theta diff hw : Nat) (repaired noLeak : Bool) : Prop :=
  dagOk = true ∧ missingPrereqs = 0 ∧ theta ≤ diff + hw ∧ diff ≤ theta + hw ∧
  repaired = true ∧ noLeak = true

/-- T1-OS (Lab 10 seL4 CDT + memfd_seal 0xF): Immutability, non-amplifying mint & 0 dangling aliases. -/
def CdtMemfdSpec (allowSeal : Bool) (payloadLen maxLen : Nat)
    (writePerm resizePerm resealPerm rightsSubOk noDangling : Bool) : Prop :=
  allowSeal = true ∧ 0 < payloadLen ∧ payloadLen ≤ maxLen ∧
  writePerm = false ∧ resizePerm = false ∧ resealPerm = false ∧
  rightsSubOk = true ∧ noDangling = true

/-- T1-Crypto (Lab 10 F_{M_61} SPDZ): Valid Beaver triple, exact modular multiplication & global-MAC. -/
def SpdzM61Spec (p a b c x y alpha openedVal openedMac beaverOut : Nat) : Prop :=
  c % p = (a * b) % p ∧ beaverOut = (x * y) % p ∧ (alpha * openedVal) % p = openedMac % p

/-- T1-Decentralized (Lab 10 FormalEcon VCG): Valid externality, DSIC (uAlt <= uTrue), and IR (0 <= uTrue). -/
def VcgDsicSpec (wOtherIn wOtherOut : Nat) (uTrue uAlt : Int) : Prop :=
  wOtherIn ≤ wOtherOut ∧ uAlt ≤ uTrue ∧ (0 : Int) ≤ uTrue

end ProofDojo.Spec
