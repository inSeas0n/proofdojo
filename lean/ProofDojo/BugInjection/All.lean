/-
  ProofDojo.BugInjection.All — Constructive BugCert Disproofs & Non-Vacuity Separations
  Consumes vendored `ConstellationCore.BugCert` & `ConstellationCore.VeriWorldControl` (v4.0.0, strictly zero-axiom `[]`).
-/
import Vendor.ConstellationCoreSingle
import ProofDojo.Labs.OsLandlockLab
import ProofDojo.Labs.CryptoFrostLab
import ProofDojo.Labs.DecentMlsTreeKemLab
import ProofDojo.Labs.OsEbpfAlu32Lab
import ProofDojo.Labs.DecentBftQuorumLab
import ProofDojo.Labs.OsRealmWasiLab
import ProofDojo.Labs.DecentC2spPeerDasLab
import ProofDojo.Labs.LearningRlvrZpdLab
import ProofDojo.Labs.VeriWorldControlLab
import ProofDojo.Labs.DecentCoopProofPoolLab
import ProofDojo.Labs.CertMpcCdtLab
import ProofDojo.Labs.RealCodeCvePedagogyLab
import ProofDojo.BugInjection.PcekH13
import ProofDojo.BugInjection.PqcAttestH14

namespace ProofDojo.BugInjection

open ConstellationCore.BugCert
open ConstellationCore.VeriWorldControl
open ConstellationCore.CoopPoolReciprocity
open ConstellationCore.CertKernelMPC
open ConstellationCore.RealCodeCvePedagogy
open ProofDojo.Labs.OsLandlock
open ProofDojo.Labs.CryptoFrost
open ProofDojo.Labs.DecentMls
open ProofDojo.Labs.OsEbpfAlu32
open ProofDojo.Labs.DecentBftQuorum
open ProofDojo.Labs.OsRealmWasi
open ProofDojo.Labs.DecentC2spPeerDas
open ProofDojo.Labs.LearningRlvrZpd
open ProofDojo.Labs.VeriWorldControl
open ProofDojo.Labs.DecentCoopProofPool
open ProofDojo.Labs.CertMpcCdt
open ProofDojo.Labs.RealCodeCve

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

/-! ### H6 (OS — Confidential Realm + WASI): Debug Strap & Host-Alias Bypass Admits Compromised Realm -/

/-- Buggy Realm+WASI gate omits `debugDisabled` and `hostAliasCount == 0` checks. -/
def buggyRealmWasiAdmit (r : RealmWasiState) : Bool :=
  r.rimMatches && r.remChainValid &&
  Nat.beq r.wasiGranted (wasiCapAttenuate r.wasiParent r.wasiRequested) &&
  wasiCapSubset r.wasiGranted r.wasiParent && Nat.beq r.ambientFdCount 0

/-- Exploit witness: attested RIM/REM and attenuated WASI, yet hardware debug strap is ENABLED (`debugDisabled = false`). -/
def h6Witness : RealmWasiState :=
  ⟨true, true, false, 0, 255, 15, 15, 0⟩

def realmRejectsExploit (gate : RealmWasiState → Bool) (r : RealmWasiState) : Bool :=
  !(gate r)

theorem h6_realm_clean_rejects :
    realmRejectsExploit realmWasiAdmit h6Witness = true := rfl

theorem h6_realm_buggy_accepts_exploit :
    realmRejectsExploit buggyRealmWasiAdmit h6Witness = false := rfl

theorem h6_realm_disproof :
    ¬ (∀ r : RealmWasiState, realmRejectsExploit buggyRealmWasiAdmit r = true) :=
  disproof_forall_bool (realmRejectsExploit buggyRealmWasiAdmit)
    h6Witness h6_realm_buggy_accepts_exploit

theorem h6_realm_nonvacuous :
    realmRejectsExploit realmWasiAdmit ≠ realmRejectsExploit buggyRealmWasiAdmit :=
  clean_ne_buggy_of_bool_witness
    (realmRejectsExploit realmWasiAdmit)
    (realmRejectsExploit buggyRealmWasiAdmit)
    h6Witness h6_realm_clean_rejects h6_realm_buggy_accepts_exploit

/-! ### H7 (Decentralized — C2SP Witness Quorum + PeerDAS): Under-Quorum `2t <= n + f` Admits Split-View -/

/-- Buggy C2SP+PeerDAS gate omits `n + f < 2 * t` quorum intersection check. -/
def buggyC2spPeerDasAdmit (d : C2spPeerDasState) : Bool :=
  Nat.ble 4 d.witnessCount && Nat.ble d.quorumThreshold d.witnessCount &&
  Nat.ble d.quorumThreshold d.cosigCount && Nat.ble d.cosigCount d.witnessCount &&
  Nat.beq d.leafPrefix 0 && Nat.beq d.nodePrefix 1 &&
  Nat.ble d.prevTreeSize d.nextTreeSize && d.consistencyValid &&
  Nat.ble 1 d.dasDataCols && Nat.ble d.dasWithheldCols d.dasDataCols &&
  Nat.ble 16 d.dasMinSamples && Nat.ble d.dasMinSamples d.dasSamples

/-- Exploit witness: `n = 4, f = 1, t = 2` (`2t = 4 <= 5 = n + f`), enabling zero-honest-overlap split-view. -/
def h7Witness : C2spPeerDasState :=
  ⟨4, 1, 2, 2, 0, 1, 100, 120, true, 64, 16, 16, 16⟩

def c2spRejectsExploit (gate : C2spPeerDasState → Bool) (d : C2spPeerDasState) : Bool :=
  !(gate d)

theorem h7_c2sp_clean_rejects :
    c2spRejectsExploit c2spPeerDasAdmit h7Witness = true := rfl

theorem h7_c2sp_buggy_accepts_exploit :
    c2spRejectsExploit buggyC2spPeerDasAdmit h7Witness = false := rfl

theorem h7_c2sp_disproof :
    ¬ (∀ d : C2spPeerDasState, c2spRejectsExploit buggyC2spPeerDasAdmit d = true) :=
  disproof_forall_bool (c2spRejectsExploit buggyC2spPeerDasAdmit)
    h7Witness h7_c2sp_buggy_accepts_exploit

theorem h7_c2sp_nonvacuous :
    c2spRejectsExploit c2spPeerDasAdmit ≠ c2spRejectsExploit buggyC2spPeerDasAdmit :=
  clean_ne_buggy_of_bool_witness
    (c2spRejectsExploit c2spPeerDasAdmit)
    (c2spRejectsExploit buggyC2spPeerDasAdmit)
    h7Witness h7_c2sp_clean_rejects h7_c2sp_buggy_accepts_exploit

/-! ### H8 (Learning x Teaching — RLVR e-Process + Q-Matrix ZPD): Unkilled-Mutant Reward Hacking Bypass -/

structure RlvrZpdCase where
  rlvr : RlvrEProcessState
  zpd : TeachingZpdState
  deriving Repr, DecidableEq

/-- Buggy RLVR+ZPD gate skips the `mutantKilled` `e = 0` veto, allowing reward-hacked promotion. -/
def buggyRlvrZpdAdmit (l : RlvrEProcessState) (t : TeachingZpdState) : Bool :=
  l.verifierBacked && l.kernel6Clean &&
  Nat.ble 1 l.scale && Nat.ble 20 l.invAlpha &&
  Nat.ble (l.scale * l.invAlpha) ((l.wealthPrev * l.rawEValue) / l.scale) &&
  teachingZpdAdmit t

/-- Exploit witness: high raw `e`-value (`5x`) & valid ZPD, yet BugInjection mutant was NOT killed (`mutantKilled = false`). -/
def h8Witness : RlvrZpdCase :=
  ⟨⟨true, false, true, 1000000, 20, 10000000, 5000000⟩,
   ⟨true, 7, 7, 500, 510, 50, true, true⟩⟩

def rlvrZpdRejectsExploit (gate : RlvrEProcessState → TeachingZpdState → Bool) (c : RlvrZpdCase) : Bool :=
  !(gate c.rlvr c.zpd)

theorem h8_rlvr_clean_rejects :
    rlvrZpdRejectsExploit rlvrZpdMasteryAdmit h8Witness = true := rfl

theorem h8_rlvr_buggy_accepts_exploit :
    rlvrZpdRejectsExploit buggyRlvrZpdAdmit h8Witness = false := rfl

theorem h8_rlvr_disproof :
    ¬ (∀ c : RlvrZpdCase, rlvrZpdRejectsExploit buggyRlvrZpdAdmit c = true) :=
  disproof_forall_bool (rlvrZpdRejectsExploit buggyRlvrZpdAdmit)
    h8Witness h8_rlvr_buggy_accepts_exploit

theorem h8_rlvr_nonvacuous :
    rlvrZpdRejectsExploit rlvrZpdMasteryAdmit ≠ rlvrZpdRejectsExploit buggyRlvrZpdAdmit :=
  clean_ne_buggy_of_bool_witness
    (rlvrZpdRejectsExploit rlvrZpdMasteryAdmit)
    (rlvrZpdRejectsExploit buggyRlvrZpdAdmit)
    h8Witness h8_rlvr_clean_rejects h8_rlvr_buggy_accepts_exploit

/-! ### H9 (Lab 10 — VeriWorldControl 6-Pillar Synthesis): Incomplete ML-KEM Chunks Bypass PQ-PCS -/

structure VwcPqPcsCase where
  state : PqPcsState
  msgEpoch : Nat

/-- Exploit witness: quantum-compromised PQ-PCS ratchet with only 2 of 4 ML-KEM chunks received. -/
def h9Witness : VwcPqPcsCase :=
  ⟨{ canonicalBundle.crypto with chunksReceived := 2, chunksTotal := 4 }, 8⟩

def vwcPqPcsRejectsExploit (gate : PqPcsState → Nat → Bool) (c : VwcPqPcsCase) : Bool :=
  !(gate c.state c.msgEpoch)

theorem h9_vwc_clean_rejects :
    vwcPqPcsRejectsExploit pqPcsTransitionAdmit h9Witness = true := rfl

theorem h9_vwc_buggy_accepts_exploit :
    vwcPqPcsRejectsExploit mutantM03CryptoAcceptIncompleteChunks h9Witness = false := rfl

theorem h9_vwc_disproof :
    ¬ (∀ c : VwcPqPcsCase, vwcPqPcsRejectsExploit mutantM03CryptoAcceptIncompleteChunks c = true) :=
  disproof_forall_bool (vwcPqPcsRejectsExploit mutantM03CryptoAcceptIncompleteChunks)
    h9Witness h9_vwc_buggy_accepts_exploit

theorem h9_vwc_nonvacuous :
    vwcPqPcsRejectsExploit pqPcsTransitionAdmit ≠
    vwcPqPcsRejectsExploit mutantM03CryptoAcceptIncompleteChunks :=
  clean_ne_buggy_of_bool_witness
    (vwcPqPcsRejectsExploit pqPcsTransitionAdmit)
    (vwcPqPcsRejectsExploit mutantM03CryptoAcceptIncompleteChunks)
    h9Witness h9_vwc_clean_rejects h9_vwc_buggy_accepts_exploit

/-! ### H10 (Lab 11 — DecentCoopProofPool): Ceiling-Rounding Sybil Credit Amplification -/

structure CoopSybilCase where
  rewardPool : Nat
  denom : Nat
  weights : List Nat

/-- Buggy Sybil allocator uses ceiling division `(r * w + d - 1) / d`, letting split identities mint > single identity. -/
def buggySybilSplitCredit (r d : Nat) (ws : List Nat) : Nat :=
  ws.foldl (fun acc w => acc + (r * w + d - 1) / d) 0

/-- Exploit witness: splitting weight 2 into `[1, 1]` under `r = 5, d = 2` mints `3 + 3 = 6 > 5`. -/
def h10Witness : CoopSybilCase :=
  ⟨5, 2, [1, 1]⟩

def coopSybilNoAmplifyCheck (alloc : Nat → Nat → List Nat → Nat) (c : CoopSybilCase) : Bool :=
  Nat.ble (alloc c.rewardPool c.denom c.weights) ((c.rewardPool * sumWeights c.weights) / c.denom)

theorem h10_coop_sybil_clean_holds :
    coopSybilNoAmplifyCheck sybilSplitCredit h10Witness = true := rfl

theorem h10_coop_sybil_buggy_amplifies :
    coopSybilNoAmplifyCheck buggySybilSplitCredit h10Witness = false := rfl

theorem h10_coop_sybil_disproof :
    ¬ (∀ c : CoopSybilCase, coopSybilNoAmplifyCheck buggySybilSplitCredit c = true) :=
  disproof_forall_bool (coopSybilNoAmplifyCheck buggySybilSplitCredit)
    h10Witness h10_coop_sybil_buggy_amplifies

theorem h10_coop_sybil_nonvacuous :
    coopSybilNoAmplifyCheck sybilSplitCredit ≠ coopSybilNoAmplifyCheck buggySybilSplitCredit :=
  clean_ne_buggy_of_bool_witness
    (coopSybilNoAmplifyCheck sybilSplitCredit)
    (coopSybilNoAmplifyCheck buggySybilSplitCredit)
    h10Witness h10_coop_sybil_clean_holds h10_coop_sybil_buggy_amplifies

/-! ### H11 (Lab 12 — CertMpcCdt): Unsealed memfd Code Page Bypassing 0xF Immutability -/

structure MemfdSealCase where
  allowSeal : Bool
  sealMask : Nat
  payloadLen : Nat
  maxLen : Nat

/-- Buggy memfd admission skips `memfdSealsComplete` (`0xF`), allowing writable code pages. -/
def buggyMemfdCodePageAdmit (allowSeal : Bool) (_sealMask payloadLen maxLen : Nat) : Bool :=
  allowSeal && decide (0 < payloadLen) && decide (payloadLen ≤ maxLen)

/-- Exploit witness: `sealMask = 7` (missing `F_SEAL_WRITE = 8`) with valid `allowSeal` and payload bounds. -/
def h11Witness : MemfdSealCase :=
  ⟨true, 7, 4096, 65536⟩

def memfdRejectsUnsealedExploit (gate : Bool → Nat → Nat → Nat → Bool) (c : MemfdSealCase) : Bool :=
  !(gate c.allowSeal c.sealMask c.payloadLen c.maxLen)

theorem h11_cert_mpc_clean_rejects :
    memfdRejectsUnsealedExploit memfdCodePageAdmit h11Witness = true := rfl

theorem h11_cert_mpc_buggy_accepts_exploit :
    memfdRejectsUnsealedExploit buggyMemfdCodePageAdmit h11Witness = false := rfl

theorem h11_cert_mpc_disproof :
    ¬ (∀ c : MemfdSealCase, memfdRejectsUnsealedExploit buggyMemfdCodePageAdmit c = true) :=
  disproof_forall_bool (memfdRejectsUnsealedExploit buggyMemfdCodePageAdmit)
    h11Witness h11_cert_mpc_buggy_accepts_exploit

theorem h11_cert_mpc_nonvacuous :
    memfdRejectsUnsealedExploit memfdCodePageAdmit ≠
    memfdRejectsUnsealedExploit buggyMemfdCodePageAdmit :=
  clean_ne_buggy_of_bool_witness
    (memfdRejectsUnsealedExploit memfdCodePageAdmit)
    (memfdRejectsUnsealedExploit buggyMemfdCodePageAdmit)
    h11Witness h11_cert_mpc_clean_rejects h11_cert_mpc_buggy_accepts_exploit

/-! ### H12 (Lab 13 — RealCodeCve): Pre-Commit Hint Peek Bypasses Anti-Peek Gate -/

/-- Buggy anti-peek gate omits the `preCommitHintPeeks == 0` check, awarding credit after hint peeks. -/
def buggyCveAntiPeekAllowPeek (a : CveDrillAttempt) : Bool :=
  Nat.blt a.commitReveal.commitRound a.commitReveal.revealRound &&
  Nat.beq a.commitReveal.attemptCommitDigest a.commitReveal.expectedCommitDigest &&
  Nat.ble a.commitReveal.cltLoad a.commitReveal.cltBudget &&
  Nat.beq a.sorryCount 0 &&
  Nat.beq a.bugClassCode a.expectedBugClassCode &&
  a.pillarPatchOk

/-- Exploit witness: canonical Lab 13 attempt mutated with `preCommitHintPeeks := 1`. -/
def h12Witness : CveDrillAttempt :=
  { canonicalLab10Attempt with
    commitReveal := { canonicalLab10CommitReveal with preCommitHintPeeks := 1 } }

def cvePeekRejectsExploit (gate : CveDrillAttempt → Bool) (a : CveDrillAttempt) : Bool :=
  !(gate a)

theorem h12_cve_peek_clean_rejects :
    cvePeekRejectsExploit cveAntiPeekOk h12Witness = true := rfl

theorem h12_cve_peek_buggy_accepts_exploit :
    cvePeekRejectsExploit buggyCveAntiPeekAllowPeek h12Witness = false := rfl

theorem h12_cve_peek_disproof :
    ¬ (∀ a : CveDrillAttempt, cvePeekRejectsExploit buggyCveAntiPeekAllowPeek a = true) :=
  disproof_forall_bool (cvePeekRejectsExploit buggyCveAntiPeekAllowPeek)
    h12Witness h12_cve_peek_buggy_accepts_exploit

theorem h12_cve_peek_nonvacuous :
    cvePeekRejectsExploit cveAntiPeekOk ≠ cvePeekRejectsExploit buggyCveAntiPeekAllowPeek :=
  clean_ne_buggy_of_bool_witness
    (cvePeekRejectsExploit cveAntiPeekOk)
    (cvePeekRejectsExploit buggyCveAntiPeekAllowPeek)
    h12Witness h12_cve_peek_clean_rejects h12_cve_peek_buggy_accepts_exploit

end ProofDojo.BugInjection
