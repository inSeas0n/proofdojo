/-
  ProofDojo.Spec.HoistedSpec — Hoisted Tier-1 Statement Definitions
  Relocates Class B Pedagogy statement definitions out of `Proofs/` into Tier-1 `Spec/`
  while preserving exact `ProofDojo.Pedagogy` namespace and downstream signatures.
-/
import ProofDojo.Spec.SecuritySpec

namespace ProofDojo.Pedagogy

open ProofDojo.Spec

/-- Ranked curriculum node; strict rank increase on prerequisite edges prevents cycles. -/
structure LessonNode where
  id : Nat
  rank : Nat
  prereqs : List Nat
  minRetentionBps : Nat
  deriving Repr, DecidableEq

/-- Learner mastery record with FSRS-compatible per-lesson retrievability in basis points [0..10000]. -/
structure LearnerState where
  mastered : List Nat
  retentionBps : List (Nat × Nat)
  deriving Repr, DecidableEq

def lookupRetention (tbl : List (Nat × Nat)) (lid : Nat) : Nat :=
  match tbl with
  | [] => 0
  | (k, v) :: rest => if k == lid then v else lookupRetention rest lid

def prereqSatisfied (st : LearnerState) (minRet : Nat) (pid : Nat) : Bool :=
  st.mastered.contains pid && decide (lookupRetention st.retentionBps pid ≥ minRet)

def inZpdFrontier (st : LearnerState) (lesson : LessonNode) : Bool :=
  (!st.mastered.contains lesson.id) &&
  lesson.prereqs.all (prereqSatisfied st lesson.minRetentionBps)

def awardMastery (proofOk bugCaught : Bool) (retBps minRetBps : Nat) : Bool :=
  proofOk && bugCaught && decide (retBps ≥ minRetBps)

def checkDagEdgeRank (uRank vRank : Nat) : Bool :=
  decide (uRank < vRank)

end ProofDojo.Pedagogy

namespace ProofDojo.Spec

/-- Structural-recursion `d`-bit bitwise AND (`a &&& b` on low `d` bits, 0 Classical.choice). -/
def andBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, a, b => ((a % 2) * (b % 2)) + 2 * andBits d (a / 2) (b / 2)

/-- Structural-recursion `d`-bit bitwise AND-NOT (`a &&& ~~~b` on low `d` bits). -/
def andNotBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, a, b => ((a % 2) * (1 - b % 2)) + 2 * andNotBits d (a / 2) (b / 2)

/-- Exact natural-number power of two (`2^n`), used for EIP-7594 PeerDAS sampling bounds. -/
def pow2Nat : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2Nat n

end ProofDojo.Spec

namespace ProofDojo.Labs.OsRealmWasi

open ProofDojo.Spec

/-- 16-bit WASI component capability attenuation (`parent &&& requested`). -/
def wasiCapAttenuate (capParent capMask : Nat) : Nat := andBits 16 capParent capMask

/-- 16-bit capability subset check (`(child &&& parent) == child`). -/
def wasiCapSubset (child parent : Nat) : Bool := Nat.beq (andBits 16 child parent) child

/-- Confidential Realm (ARM CCA / Intel TDX) + WASI capability linking witness. -/
structure RealmWasiState where
  rimMatches : Bool
  remChainValid : Bool
  debugDisabled : Bool
  hostAliasCount : Nat
  wasiParent : Nat
  wasiRequested : Nat
  wasiGranted : Nat
  ambientFdCount : Nat
  deriving DecidableEq, Repr

/-- Fail-closed Lab 7 OS admission gate (Realm attestation + WASI attenuation). -/
def realmWasiAdmit (r : RealmWasiState) : Bool :=
  r.rimMatches && r.remChainValid && r.debugDisabled && Nat.beq r.hostAliasCount 0 &&
  Nat.beq r.wasiGranted (wasiCapAttenuate r.wasiParent r.wasiRequested) &&
  wasiCapSubset r.wasiGranted r.wasiParent && Nat.beq r.ambientFdCount 0

end ProofDojo.Labs.OsRealmWasi

namespace ProofDojo.Labs.DecentC2spPeerDas

open ProofDojo.Spec

/-- C2SP witness-cosigned RFC 6962 transparency log + EIP-7594 PeerDAS state. -/
structure C2spPeerDasState where
  witnessCount : Nat
  byzantineBound : Nat
  quorumThreshold : Nat
  cosigCount : Nat
  leafPrefix : Nat
  nodePrefix : Nat
  prevTreeSize : Nat
  nextTreeSize : Nat
  consistencyValid : Bool
  dasDataCols : Nat
  dasWithheldCols : Nat
  dasSamples : Nat
  dasMinSamples : Nat
  deriving DecidableEq, Repr

/-- Exact inclusion-exclusion witness overlap size (`w1 + w2 - unionSize`). -/
def quorumOverlap (w1 w2 unionSize : Nat) : Nat := w1 + w2 - unionSize

/-- Exact PeerDAS escape-probability denominator check (`num * 2^s <= den`). -/
def peerDasEscapeBounded (escapeNum escapeDen samples : Nat) : Bool :=
  Nat.ble (escapeNum * pow2Nat samples) escapeDen

/-- Fail-closed Lab 8 Decentralized admission gate (C2SP quorum + RFC 6962 + PeerDAS). -/
def c2spPeerDasAdmit (d : C2spPeerDasState) : Bool :=
  Nat.ble 4 d.witnessCount && Nat.ble d.quorumThreshold d.witnessCount &&
  Nat.blt (d.witnessCount + d.byzantineBound) (2 * d.quorumThreshold) &&
  Nat.ble d.quorumThreshold d.cosigCount && Nat.ble d.cosigCount d.witnessCount &&
  Nat.beq d.leafPrefix 0 && Nat.beq d.nodePrefix 1 &&
  Nat.ble d.prevTreeSize d.nextTreeSize && d.consistencyValid &&
  Nat.ble 1 d.dasDataCols && Nat.ble d.dasWithheldCols d.dasDataCols &&
  Nat.ble 16 d.dasMinSamples && Nat.ble d.dasMinSamples d.dasSamples

end ProofDojo.Labs.DecentC2spPeerDas

namespace ProofDojo.Labs.LearningRlvrZpd

open ProofDojo.Spec

/-- Exact fixed-point integer `e`-process RLVR checkpoint promotion state. -/
structure RlvrEProcessState where
  verifierBacked : Bool
  mutantKilled : Bool
  kernel6Clean : Bool
  scale : Nat
  invAlpha : Nat
  wealthPrev : Nat
  rawEValue : Nat
  deriving DecidableEq, Repr

/-- Anti-reward-hacking `e`-value gate: unverified/unkilled/smuggled rewards clamp to `0`. -/
def effectiveEValue (l : RlvrEProcessState) : Nat :=
  if l.verifierBacked && l.mutantKilled && l.kernel6Clean then l.rawEValue else 0

/-- Exact integer floor wealth update (`(wealthPrev * effectiveEValue) / scale`). -/
def rlvrWealthNext (l : RlvrEProcessState) : Nat := (l.wealthPrev * effectiveEValue l) / l.scale

/-- Fail-closed RLVR `e`-process promotion gate (Ville optional-stopping threshold `1 / alpha`). -/
def rlvrEProcessAdmit (l : RlvrEProcessState) : Bool :=
  l.verifierBacked && l.mutantKilled && l.kernel6Clean &&
  Nat.ble 1 l.scale && Nat.ble 20 l.invAlpha &&
  Nat.ble (l.scale * l.invAlpha) (rlvrWealthNext l)

/-- Q-Matrix prerequisite DAG + Rasch/IRT ZPD diagnostic mastery witness. -/
structure TeachingZpdState where
  dagAcyclic : Bool
  prereqMask : Nat
  masteredMask : Nat
  learnerTheta : Nat
  itemDifficulty : Nat
  zpdHalfWidth : Nat
  mutantRepaired : Bool
  answerNotLeaked : Bool
  deriving DecidableEq, Repr

/-- Diagnostic blame bitmask: exact set of missing prerequisite skills (`prereq &&& ~~~mastered`). -/
def missingPrereqMask (t : TeachingZpdState) : Nat := andNotBits 16 t.prereqMask t.masteredMask

/-- Fail-closed Teaching Q-Matrix + Rasch ZPD admission gate. -/
def teachingZpdAdmit (t : TeachingZpdState) : Bool :=
  t.dagAcyclic && Nat.beq (missingPrereqMask t) 0 &&
  Nat.ble t.learnerTheta (t.itemDifficulty + t.zpdHalfWidth) &&
  Nat.ble t.itemDifficulty (t.learnerTheta + t.zpdHalfWidth) &&
  t.mutantRepaired && t.answerNotLeaked

/-- Combined Lab 9 Learning x Teaching mastery admission gate (RLVR e-Process + ZPD). -/
def rlvrZpdMasteryAdmit (l : RlvrEProcessState) (t : TeachingZpdState) : Bool :=
  rlvrEProcessAdmit l && teachingZpdAdmit t

end ProofDojo.Labs.LearningRlvrZpd

namespace ProofDojo.Labs.CertMpcCdt

open ProofDojo.Spec

/-- Flat seL4 Capability Derivation Tree node (`parentId == id` marks a root). -/
structure CdtNode where
  id : Nat
  parentId : Nat
  rights : Nat
  alive : Bool
  deriving DecidableEq

def findNode : List CdtNode → Nat → Option CdtNode
  | [], _ => none
  | n :: rest, cid => if Nat.beq n.id cid then some n else findNode rest cid

def isAncestorFuel : Nat → List CdtNode → Nat → Nat → Bool
  | 0, _, anc, cur => Nat.beq anc cur
  | fuel + 1, nodes, anc, cur =>
    if Nat.beq anc cur then true
    else match findNode nodes cur with
      | none => false
      | some node =>
        if Nat.beq node.parentId node.id then false
        else isAncestorFuel fuel nodes anc node.parentId

/-- 16-bit capability rights subset (`child ⊆ parent`), attenuated mint, revocation & dangling check. -/
def rightsSubset (child parent : Nat) : Bool := Nat.beq (andBits 16 child parent) child
def cdtMintRights (parentRights mask : Nat) : Nat := andBits 16 parentRights mask

def cdtRevoke (nodes : List CdtNode) (targetId : Nat) : List CdtNode :=
  nodes.map (fun n => if isAncestorFuel nodes.length nodes targetId n.id then { n with alive := false } else n)

def cdtNoDanglingAliases (nodes : List CdtNode) (targetId : Nat) : Bool :=
  nodes.all (fun n => !(isAncestorFuel nodes.length nodes targetId n.id) || !n.alive)

/-- Linux `<linux/fcntl.h>` `memfd_seal` immutability flags: SEAL=1, SHRINK=2, GROW=4, WRITE=8, ALL=15 (`0xF`). -/
def F_SEAL_IMMUTABLE_ALL : Nat := 15
def memfdSealsComplete (mask : Nat) : Bool := Nat.beq (andBits 16 mask F_SEAL_IMMUTABLE_ALL) F_SEAL_IMMUTABLE_ALL
def memfdWritePermitted (mask : Nat) : Bool := Nat.beq (andBits 16 mask 8) 0
def memfdResizePermitted (mask : Nat) : Bool := Nat.beq (andBits 16 mask 2) 0 && Nat.beq (andBits 16 mask 4) 0
def memfdResealPermitted (mask : Nat) : Bool := Nat.beq (andBits 16 mask 1) 0
def memfdCodePageAdmit (allowSeal : Bool) (sealMask payloadLen maxLen : Nat) : Bool :=
  allowSeal && memfdSealsComplete sealMask && Nat.ble 1 payloadLen && Nat.ble payloadLen maxLen

/-- 61-bit Mersenne prime `M_61 = 2^61 - 1` and modular SPDZ Beaver-triple / global-MAC arithmetic. -/
def M61 : Nat := 2305843009213693951
def modSub (p a b : Nat) : Nat := (a + (p - (b % p))) % p
def beaverEvalMod (p a b c x y : Nat) : Nat :=
  let d := modSub p x a
  let e := modSub p y b
  (c + d * b + e * a + d * e) % p
def spdzMacCheck (p alpha openedVal openedMac : Nat) : Bool := Nat.beq ((alpha * openedVal) % p) (openedMac % p)

/-- FormalEcon (`arXiv:2612.23709`) VCG Clarke-Pivot externality, allocation, payment & integer utility. -/
def vcgExternality (wOtherOut wOtherIn : Nat) : Nat := wOtherOut - wOtherIn
def vcgWins (bid wOtherOut wOtherIn : Nat) : Bool := Nat.ble wOtherOut (bid + wOtherIn)
def vcgPayment (bid wOtherOut wOtherIn : Nat) : Nat :=
  if vcgWins bid wOtherOut wOtherIn then vcgExternality wOtherOut wOtherIn else 0
def vcgUtilityInt (trueVal bid wOtherOut wOtherIn : Nat) : Int :=
  if vcgWins bid wOtherOut wOtherIn then (trueVal : Int) - (vcgExternality wOtherOut wOtherIn : Int) else 0

/-- Combined Lab 10 (CertKernelMPC): OS seL4 CDT + memfd_seal, Crypto F_{M_61} SPDZ, Decent VCG. -/
structure CertMpcCdtState where
  allowSeal : Bool
  sealMask : Nat
  payloadLen : Nat
  maxLen : Nat
  parentRights : Nat
  mintMask : Nat
  claimedChildRights : Nat
  revokeTarget : Nat
  cdtNodes : List CdtNode
  a : Nat
  b : Nat
  c : Nat
  x : Nat
  y : Nat
  alpha : Nat
  openedVal : Nat
  openedMac : Nat
  trueVal : Nat
  altBid : Nat
  wOtherOut : Nat
  wOtherIn : Nat
  deriving DecidableEq

def certMpcOsAdmit (s : CertMpcCdtState) : Bool :=
  memfdCodePageAdmit s.allowSeal s.sealMask s.payloadLen s.maxLen &&
  Nat.beq s.claimedChildRights (cdtMintRights s.parentRights s.mintMask) &&
  rightsSubset s.claimedChildRights s.parentRights &&
  cdtNoDanglingAliases (cdtRevoke s.cdtNodes s.revokeTarget) s.revokeTarget

def certMpcCryptoAdmit (s : CertMpcCdtState) : Bool :=
  Nat.beq (s.c % M61) ((s.a * s.b) % M61) &&
  Nat.beq (beaverEvalMod M61 s.a s.b s.c s.x s.y) ((s.x * s.y) % M61) &&
  spdzMacCheck M61 s.alpha s.openedVal s.openedMac

def certMpcVcgAdmit (s : CertMpcCdtState) : Bool :=
  Nat.ble s.wOtherIn s.wOtherOut &&
  decide (vcgUtilityInt s.trueVal s.altBid s.wOtherOut s.wOtherIn ≤
          vcgUtilityInt s.trueVal s.trueVal s.wOtherOut s.wOtherIn) &&
  decide ((0 : Int) ≤ vcgUtilityInt s.trueVal s.trueVal s.wOtherOut s.wOtherIn)

def certMpcCdtAdmit (s : CertMpcCdtState) : Bool :=
  certMpcOsAdmit s && certMpcCryptoAdmit s && certMpcVcgAdmit s

/-- Concrete valid Lab 10 non-vacuity inhabitant (3-node CDT, 0xF seal, M_61 SPDZ, VCG DSIC/IR). -/
def validCertMpcCdtState : CertMpcCdtState :=
  ⟨true, 15, 4096, 65536, 15, 5, 5, 2, [⟨1, 1, 15, true⟩, ⟨2, 1, 7, true⟩, ⟨3, 2, 5, true⟩],
   7, 11, 77, 13, 19, 1234567, 247, (1234567 * 247) % M61, 100, 120, 80, 20⟩

end ProofDojo.Labs.CertMpcCdt
