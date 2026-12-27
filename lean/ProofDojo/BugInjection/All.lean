/-
  ProofDojo.BugInjection.All — Constructive BugCert Disproofs & Non-Vacuity Separations
  Consumes vendored `ConstellationCore.BugCert` (v2.4.0, strictly zero-axiom `[]`).
-/
import Vendor.ConstellationCoreSingle
import ProofDojo.Labs.OsLandlockLab
import ProofDojo.Labs.CryptoFrostLab
import ProofDojo.Labs.DecentMlsTreeKemLab
import ProofDojo.Labs.OsEbpfAlu32Lab
import ProofDojo.Labs.DecentBftQuorumLab

namespace ProofDojo.BugInjection

open ConstellationCore.BugCert
open ProofDojo.Labs.OsLandlock
open ProofDojo.Labs.CryptoFrost
open ProofDojo.Labs.DecentMls
open ProofDojo.Labs.OsEbpfAlu32
open ProofDojo.Labs.DecentBftQuorum

/-! ### H1 (OS — Landlock): Bitwise OR Bug Escalates Read-Only Sandbox to Write Access -/

/-- Buggy Landlock `restrict_self` mistakenly uses bitwise OR (`capBitOr`) instead of AND (`capBitAnd`). -/
def buggyRestrictSelf (parent rule : Nat) : Nat :=
  capBitOr parent rule

def landlockNoEscCheck (fn : Nat × Nat → Nat) (inp : Nat × Nat) : Bool :=
  maskSubset (fn inp) inp.1

/-- Exploit witness: parent read-only (`1`), child ruleset requests read+write (`3`). -/
def h1Witness : Nat × Nat := (1, 3)

theorem h1_landlock_clean_safe :
    landlockNoEscCheck (fun p => restrictSelf p.1 p.2) h1Witness = true := rfl

theorem h1_landlock_buggy_escalates :
    landlockNoEscCheck (fun p => buggyRestrictSelf p.1 p.2) h1Witness = false := rfl

theorem h1_landlock_disproof :
    ¬ (∀ p : Nat × Nat, landlockNoEscCheck (fun x => buggyRestrictSelf x.1 x.2) p = true) :=
  disproof_forall_bool (landlockNoEscCheck (fun x => buggyRestrictSelf x.1 x.2))
    h1Witness h1_landlock_buggy_escalates

theorem h1_landlock_nonvacuous :
    landlockNoEscCheck (fun x => restrictSelf x.1 x.2) ≠
    landlockNoEscCheck (fun x => buggyRestrictSelf x.1 x.2) :=
  clean_ne_buggy_of_bool_witness
    (landlockNoEscCheck (fun x => restrictSelf x.1 x.2))
    (landlockNoEscCheck (fun x => buggyRestrictSelf x.1 x.2))
    h1Witness h1_landlock_clean_safe h1_landlock_buggy_escalates

/-! ### H2 (Crypto — RFC 9591 FROST): Missing Nonce-Zeroization & Binding Check Admits Forgery -/

/-- Buggy FROST gate ignores `bindingBound` and accepts already-consumed nonces (key recovery!). -/
def buggyFrostAggregate (t n : Nat) (shares : List PartialShare)
    (_bindingBound : Bool) (_nonce : NonceState) : Bool :=
  decide (1 ≤ t) && decide (t ≤ n) && decide (t ≤ shares.length)

structure FrostCase where
  t : Nat
  n : Nat
  shares : List PartialShare
  bindingBound : Bool
  nonce : NonceState
  deriving Repr, DecidableEq

/-- Exploit witness: 2-of-3 quorum replaying a `consumed` nonce with `bindingBound = false`. -/
def h2Witness : FrostCase :=
  ⟨2, 3, [⟨1, true⟩, ⟨2, true⟩], false, .consumed⟩

def frostRejectsExploit (gate : Nat → Nat → List PartialShare → Bool → NonceState → Bool)
    (c : FrostCase) : Bool :=
  !(gate c.t c.n c.shares c.bindingBound c.nonce)

theorem h2_frost_clean_rejects :
    frostRejectsExploit frostAggregateSafe h2Witness = true := rfl

theorem h2_frost_buggy_accepts_exploit :
    frostRejectsExploit buggyFrostAggregate h2Witness = false := rfl

theorem h2_frost_disproof :
    ¬ (∀ c : FrostCase, frostRejectsExploit buggyFrostAggregate c = true) :=
  disproof_forall_bool (frostRejectsExploit buggyFrostAggregate)
    h2Witness h2_frost_buggy_accepts_exploit

theorem h2_frost_nonvacuous :
    frostRejectsExploit frostAggregateSafe ≠ frostRejectsExploit buggyFrostAggregate :=
  clean_ne_buggy_of_bool_witness
    (frostRejectsExploit frostAggregateSafe)
    (frostRejectsExploit buggyFrostAggregate)
    h2Witness h2_frost_clean_rejects h2_frost_buggy_accepts_exploit

/-! ### H3 (Decentralized — RFC 9420 MLS TreeKEM): Skipped Parent-Hash & FS Erasure Breach -/

/-- Buggy MLS commit gate omits `parentHashValid` and `oldEpochZeroized` checks. -/
def buggyMlsCommitSafe (c : MlsCommit) : Bool :=
  decide (1 ≤ c.nLeaves) &&
  decide (c.targetNodeIdx < ratchetTreeNodes c.nLeaves) &&
  decide (c.epochAfter = c.epochBefore + 1)

/-- Exploit witness: forged TreeKEM parent-hash (`false`) + un-erased old epoch key (`false`). -/
def h3Witness : MlsCommit :=
  ⟨7, 8, 4, 3, false, false, true, true⟩

def mlsRejectsExploit (gate : MlsCommit → Bool) (c : MlsCommit) : Bool :=
  !(gate c)

theorem h3_mls_clean_rejects :
    mlsRejectsExploit mlsCommitSafe h3Witness = true := rfl

theorem h3_mls_buggy_accepts_exploit :
    mlsRejectsExploit buggyMlsCommitSafe h3Witness = false := rfl

theorem h3_mls_disproof :
    ¬ (∀ c : MlsCommit, mlsRejectsExploit buggyMlsCommitSafe c = true) :=
  disproof_forall_bool (mlsRejectsExploit buggyMlsCommitSafe)
    h3Witness h3_mls_buggy_accepts_exploit

theorem h3_mls_nonvacuous :
    mlsRejectsExploit mlsCommitSafe ≠ mlsRejectsExploit buggyMlsCommitSafe :=
  clean_ne_buggy_of_bool_witness
    (mlsRejectsExploit mlsCommitSafe)
    (mlsRejectsExploit buggyMlsCommitSafe)
    h3Witness h3_mls_clean_rejects h3_mls_buggy_accepts_exploit

/-! ### H4 (OS — Linux eBPF ALU32): Sign-Extension Confusion Admits Unsigned OOB Offset -/

structure EbpfCase where
  bounds : RegBounds32
  addImm : Nat
  bufLen : Nat
  deriving Repr, DecidableEq

/-- Exploit witness: `v = 0xFFFFFFFF` (`s32 = -1`) accepted as `< 64` by signed-only check. -/
def h4Witness : EbpfCase :=
  ⟨cveAlu32SignBounds, 0, 64⟩

def ebpfRejectsExploit (gate : RegBounds32 → Nat → Nat → Bool) (c : EbpfCase) : Bool :=
  !(gate c.bounds c.addImm c.bufLen)

theorem h4_ebpf_clean_rejects :
    ebpfRejectsExploit ebpfAlu32AccessSafe h4Witness = true := rfl

theorem h4_ebpf_buggy_accepts_exploit :
    ebpfRejectsExploit buggyEbpfAlu32AccessSafe h4Witness = false := rfl

theorem h4_ebpf_disproof :
    ¬ (∀ c : EbpfCase, ebpfRejectsExploit buggyEbpfAlu32AccessSafe c = true) :=
  disproof_forall_bool (ebpfRejectsExploit buggyEbpfAlu32AccessSafe)
    h4Witness h4_ebpf_buggy_accepts_exploit

theorem h4_ebpf_nonvacuous :
    ebpfRejectsExploit ebpfAlu32AccessSafe ≠ ebpfRejectsExploit buggyEbpfAlu32AccessSafe :=
  clean_ne_buggy_of_bool_witness
    (ebpfRejectsExploit ebpfAlu32AccessSafe)
    (ebpfRejectsExploit buggyEbpfAlu32AccessSafe)
    h4Witness h4_ebpf_clean_rejects h4_ebpf_buggy_accepts_exploit

/-! ### H5 (Decentralized — BFT 3f+1 Quorum): Sub-Quorum `q = 2f` Admits Split-Brain Equivocation -/

structure BftCase where
  n : Nat
  f : Nat
  q1 : Nat
  q2 : Nat
  deriving Repr, DecidableEq

/-- Exploit witness: `n = 4, f = 1, q1 = q2 = 2 (= 2f)` has zero honest intersection. -/
def h5Witness : BftCase :=
  ⟨4, 1, 2, 2⟩

def bftRejectsExploit (gate : Nat → Nat → Nat → Nat → Bool) (c : BftCase) : Bool :=
  !(gate c.n c.f c.q1 c.q2)

theorem h5_bft_clean_rejects :
    bftRejectsExploit bftQuorumSafe h5Witness = true := rfl

theorem h5_bft_buggy_accepts_exploit :
    bftRejectsExploit buggyBftQuorumSafe h5Witness = false := rfl

theorem h5_bft_disproof :
    ¬ (∀ c : BftCase, bftRejectsExploit buggyBftQuorumSafe c = true) :=
  disproof_forall_bool (bftRejectsExploit buggyBftQuorumSafe)
    h5Witness h5_bft_buggy_accepts_exploit

theorem h5_bft_nonvacuous :
    bftRejectsExploit bftQuorumSafe ≠ bftRejectsExploit buggyBftQuorumSafe :=
  clean_ne_buggy_of_bool_witness
    (bftRejectsExploit bftQuorumSafe)
    (bftRejectsExploit buggyBftQuorumSafe)
    h5Witness h5_bft_clean_rejects h5_bft_buggy_accepts_exploit

end ProofDojo.BugInjection
