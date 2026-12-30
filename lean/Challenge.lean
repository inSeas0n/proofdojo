/-
  Challenge.lean — Palomar Mirror of All 301 Audited ProofDojo v1.1.0 Theorems & Exact Axiom Pins
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Every audited theorem across Pedagogy/ZPD, all 15 unified labs (Landlock, FROST, MLS TreeKEM,
  Linux eBPF ALU32, BFT 3f+1 Quorum, GAR & Reflected Fenchel-Young, VeriEpoch Confidential
  Realm+WASI, C2SP+PeerDAS, Anytime-Valid e-Process RLVR+Q-Matrix ZPD, VeriWorldControl
  Six-Pillar Synthesis × Kernel #6, DecentCoopProofPool Reciprocity, CertKernelMPC seL4 CDT +
  F_{M_61} SPDZ + VCG Escrow, RealCodeCvePedagogy Pillar 52, ProofCarryingExecKernel Pillar 53,
  and PqcProofAttest Pillar 54 NIST FIPS 203 ML-KEM + DSSE/BFT Proof-Carrying Attestation),
  BugInjection H1-H14, and NonVacuity is restated with its exact unabbreviated type and pinned via
  `#guard_msgs (whitespace := lax) in #print axioms` confirming axiom ceiling strictly <= {propext}.
-/
import ProofDojo

open ProofDojo.Spec
open ProofDojo.Pedagogy
open ProofDojo.GarReflectedFy
open ProofDojo.Labs.OsLandlock
open ProofDojo.Labs.CryptoFrost
open ProofDojo.Labs.DecentMls
open ProofDojo.Labs.OsEbpfAlu32
open ProofDojo.Labs.DecentBftQuorum
open ProofDojo.Labs.OsRealmWasi
open ProofDojo.Labs.DecentC2spPeerDas
open ProofDojo.Labs.LearningRlvrZpd
open ProofDojo.Labs.VeriWorldControl
open ConstellationCore.VeriWorldControl
open ConstellationCore.TrustedClosure
open ProofDojo.BugInjection
open ProofDojo.NonVacuity

namespace ProofDojo.Challenge

/-! ## Module 1: Pedagogy, Prerequisite-DAG & ZPD Mastery Kernel (8 Theorems) -/

example (proofOk bugCaught : Bool) (retBps minRetBps : Nat)
    (h : awardMastery proofOk bugCaught retBps minRetBps = true) :
    MasteryGateSpec proofOk bugCaught retBps minRetBps :=
  awardMastery_sound proofOk bugCaught retBps minRetBps h

example (proofOk bugCaught : Bool) (retBps minRetBps : Nat)
    (h : MasteryGateSpec proofOk bugCaught retBps minRetBps) :
    awardMastery proofOk bugCaught retBps minRetBps = true :=
  awardMastery_complete proofOk bugCaught retBps minRetBps h

example (st : LearnerState) (l : LessonNode)
    (h : inZpdFrontier st l = true) : st.mastered.contains l.id = false :=
  inZpdFrontier_unmastered st l h

example {α : Type} (p : α → Bool) (xs : List α)
    (h : xs.all p = true) (x : α) (hx : x ∈ xs) : p x = true :=
  listAll_mem_true p xs h x hx

example (st : LearnerState) (l : LessonNode)
    (h : inZpdFrontier st l = true) :
    ∀ p, p ∈ l.prereqs →
      st.mastered.contains p = true ∧ lookupRetention st.retentionBps p ≥ l.minRetentionBps :=
  inZpdFrontier_prereqs_ok st l h

example (ru rv : Nat)
    (huv : checkDagEdgeRank ru rv = true) (hvu : checkDagEdgeRank rv ru = true) : False :=
  dagRank_no_two_cycle ru rv huv hvu

example (ru rv rw : Nat)
    (h1 : checkDagEdgeRank ru rv = true)
    (h2 : checkDagEdgeRank rv rw = true)
    (h3 : checkDagEdgeRank rw ru = true) : False :=
  dagRank_no_three_cycle ru rv rw h1 h2 h3

example (p b : Bool) (r m1 m2 : Nat)
    (hle : m1 ≤ m2) (h : awardMastery p b r m2 = true) :
    awardMastery p b r m1 = true :=
  awardMastery_floor_monotone p b r m1 m2 hle h

/-! ## Lab 1: OS Pillar — Linux Landlock LSM (6 Theorems) -/

example (sub sup : Nat) (hsub : maskSubset sub sup = true) :
    LandlockNoEscalation sup sub :=
  maskSubset_sound sub sup hsub

example (parent rule : Nat) :
    LandlockNoEscalation parent (restrictSelf parent rule) :=
  restrictSelf_no_escalation parent rule

example (rules : List Nat) (parent : Nat) :
    LandlockNoEscalation parent (applyRules parent rules) :=
  applyRules_no_escalation rules parent

example (req knownAbi : Nat) :
    LandlockNoEscalation knownAbi (abiMaskSanitize req knownAbi) :=
  abiMaskSanitize_bounded req knownAbi

example (src dst : Nat) (h : renameAllowed src dst = true) :
    LandlockNoEscalation src dst :=
  renameAllowed_no_escalation src dst h

example (parent rule knownAbi dstDomain : Nat)
    (h : landlockTransitionSafe parent rule knownAbi dstDomain = true) :
    LandlockNoEscalation parent (restrictSelf parent (abiMaskSanitize rule knownAbi)) ∧
    LandlockNoEscalation knownAbi (abiMaskSanitize rule knownAbi) ∧
    LandlockNoEscalation (restrictSelf parent (abiMaskSanitize rule knownAbi)) dstDomain :=
  landlockTransitionSafe_sound parent rule knownAbi dstDomain h

/-! ## Lab 2: Crypto × Decentralized — RFC 9591 FROST (4 Theorems) -/

example (ns next : NonceState)
    (h : consumeNonce ns = some next) : ns = .fresh ∧ next = .zeroized :=
  consumeNonce_requires_fresh ns next h

example (shares : List PartialShare)
    (h : findInvalidSigner shares = none) (s : PartialShare) (hs : s ∈ shares) :
    s.valid = true :=
  findInvalidSigner_none_all_valid shares h s hs

example (shares : List PartialShare) (cid : Nat)
    (h : findInvalidSigner shares = some cid) :
    ∃ s, s ∈ shares ∧ s.signerId = cid ∧ s.valid = false :=
  findInvalidSigner_some_is_invalid shares cid h

example (t n : Nat) (shares : List PartialShare)
    (bindingBound : Bool) (nonce : NonceState)
    (h : frostAggregateSafe t n shares bindingBound nonce = true) :
    FrostSignSafe t n shares.length bindingBound (nonce == .fresh)
      (findInvalidSigner shares).isNone :=
  frostAggregateSafe_sound t n shares bindingBound nonce h

/-! ## Lab 3: Decentralized × Crypto — RFC 9420 MLS TreeKEM (3 Theorems) -/

example (n : Nat) (hn : 1 ≤ n) : ratchetTreeNodes n = 2 * n - 1 :=
  ratchetTreeNodes_pos n hn

example (c : MlsCommit) (h : mlsCommitSafe c = true) :
    MlsCommitSafe c.epochBefore c.epochAfter c.nLeaves c.targetNodeIdx
      c.parentHashValid c.oldEpochZeroized c.freshLeafEntropy c.singleCommitWinner :=
  mlsCommitSafe_sound c h

example (c : MlsCommit) (h : mlsCommitSafe c = true) :
    c.epochBefore < c.epochAfter :=
  mlsCommitSafe_epoch_strict_gt c h

/-! ## Lab 4: OS × Open Source — Linux eBPF ALU32 Verifier (9 Theorems) -/

example (v : Nat) (hv : v < u32SignBit) : u32ToS32 v = (v : Int) :=
  u32ToS32_nonneg_of_lt_signBit v hv

example (v : Nat) (hlo : u32SignBit ≤ v) (hhi : v ≤ u32MaxLimit) :
    u32ToS32 v < (0 : Int) :=
  u32ToS32_neg_of_ge_signBit v hlo hhi

example (v : Nat) (hhi : v ≤ u32MaxLimit) (hnn : (0 : Int) ≤ u32ToS32 v) :
    v < u32SignBit :=
  lt_signBit_of_u32ToS32_nonneg v hhi hnn

example (b : RegBounds32) (v : Nat)
    (hc : b.Contains v) (hnn : (0 : Int) ≤ u32ToS32 v) :
    (refineSignedNonNeg b).Contains v ∧ v < u32SignBit :=
  refineSignedNonNeg_sound b v hc hnn

example (v k : Nat) (h : v + k ≤ u32MaxLimit) :
    alu32AddWrap v k = v + k :=
  alu32AddWrap_no_wrap v k h

example (b : RegBounds32) (addImm bufLen : Nat)
    (h : ebpfAlu32AccessSafe b addImm bufLen = true) :
    EbpfAlu32AccessSpec b.u32Min b.u32Max b.s32Min b.s32Max addImm bufLen :=
  ebpfAlu32AccessSafe_sound b addImm bufLen h

example (b : RegBounds32) (addImm bufLen v : Nat)
    (h : ebpfAlu32AccessSafe b addImm bufLen = true) (hv : b.Contains v) :
    alu32AddWrap v addImm = v + addImm ∧
    alu32AddWrap v addImm < bufLen ∧
    u32ToS32 v = (v : Int) :=
  ebpfAlu32AccessSafe_concrete_in_bounds b addImm bufLen v h hv

example :
    cveAlu32SignBounds.Contains 4294967295 ∧
    u32ToS32 4294967295 = -1 ∧
    ¬ (alu32AddWrap 4294967295 0 < 64) ∧
    buggyEbpfAlu32AccessSafe cveAlu32SignBounds 0 64 = true ∧
    ebpfAlu32AccessSafe cveAlu32SignBounds 0 64 = false :=
  ebpf_alu32_sign_confusion_counterexample

example :
    ¬ (∀ (b : RegBounds32) (addImm bufLen v : Nat),
        buggyEbpfAlu32AccessSafe b addImm bufLen = true →
        b.Contains v →
        alu32AddWrap v addImm < bufLen) :=
  ebpf_alu32_sign_confusion_disproof

/-! ## Lab 5: Decentralized × Crypto — BFT 3f+1 Quorum Intersection (11 Theorems) -/

example (vs : List ValidatorState) :
    q1Count vs + q2Count vs ≤ vs.length + overlapCount vs :=
  quorum_overlap_inclusion_exclusion vs

example (vs : List ValidatorState) :
    overlapCount vs ≤ byzCount vs + honestOverlapCount vs :=
  overlap_le_byz_add_honest_overlap vs

example (p : ValidatorState → Bool) (vs : List ValidatorState)
    (h : 1 ≤ countPred p vs) : ∃ v, v ∈ vs ∧ p v = true :=
  countPred_pos_implies_exists p vs h

example (vs : List ValidatorState) (f : Nat)
    (hbyz : byzCount vs ≤ f) (hq : vs.length + f < q1Count vs + q2Count vs) :
    1 ≤ honestOverlapCount vs :=
  bft_honest_overlap_pos vs f hbyz hq

example (vs : List ValidatorState) (f : Nat)
    (hbyz : byzCount vs ≤ f) (hq : vs.length + f < q1Count vs + q2Count vs) :
    ∃ v, v ∈ vs ∧ v.honest = true ∧ v.inQ1 = true ∧ v.inQ2 = true :=
  bft_exists_honest_intersection vs f hbyz hq

example (vs : List ValidatorState) (f b1 b2 : Nat)
    (hbyz : byzCount vs ≤ f) (hq : vs.length + f < q1Count vs + q2Count vs)
    (hhonest : ∀ v, v ∈ vs → v.honest = true → v.inQ1 = true → v.inQ2 = true → b1 = b2) :
    b1 = b2 :=
  bft_no_equivocation vs f b1 b2 hbyz hq hhonest

example (n f q1 q2 : Nat)
    (hn : 3 * f + 1 ≤ n) (hq1 : n - f ≤ q1) (hq2 : n - f ≤ q2)
    (h1n : q1 ≤ n) (h2n : q2 ≤ n) :
    bftQuorumSafe n f q1 q2 = true :=
  bft_classic_quorum_safe n f q1 q2 hn hq1 hq2 h1n h2n

example (n f q1 q2 : Nat) (h : bftQuorumSafe n f q1 q2 = true) :
    BftQuorumIntersectionSpec n f q1 q2 :=
  bftQuorumSafe_sound n f q1 q2 h

example :
    splitBrainRoster4.length = 4 ∧
    byzCount splitBrainRoster4 = 1 ∧
    q1Count splitBrainRoster4 = 2 ∧
    q2Count splitBrainRoster4 = 2 ∧
    honestOverlapCount splitBrainRoster4 = 0 ∧
    buggyBftQuorumSafe 4 1 2 2 = true ∧
    bftQuorumSafe 4 1 2 2 = false :=
  bft_subquorum_2f_splitbrain_minimal

example (f : Nat) :
    (mkSubquorumSplitBrain f).length = 3 * f + 1 ∧
    byzCount (mkSubquorumSplitBrain f) = f ∧
    q1Count (mkSubquorumSplitBrain f) = 2 * f ∧
    q2Count (mkSubquorumSplitBrain f) = 2 * f ∧
    honestOverlapCount (mkSubquorumSplitBrain f) = 0 :=
  bft_subquorum_2f_splitbrain_parametric f

example :
    ¬ (∀ (n f q1 q2 : Nat) (vs : List ValidatorState),
        buggyBftQuorumSafe n f q1 q2 = true →
        vs.length = n →
        byzCount vs ≤ f →
        q1Count vs = q1 →
        q2Count vs = q2 →
        1 ≤ honestOverlapCount vs) :=
  bft_subquorum_buggy_disproof

/-! ## Lab 7 (VeriEpoch OS): Confidential Realm Attestation + WASI Attenuation (10 Theorems) -/

example (d a b : Nat) : andBits d a b = andBits d b a :=
  andBits_comm d a b

example (d a b c : Nat) : andBits d (andBits d a b) c = andBits d a (andBits d b c) :=
  andBits_assoc d a b c

example (d a b : Nat) : andBits d (andBits d a b) a = andBits d a b :=
  andBits_absorb_left d a b

example (d a b : Nat) : andNotBits d (andBits d a b) a = 0 :=
  andNotBits_of_andBits_zero d a b

example (capParent capMask : Nat) :
    wasiCapSubset (wasiCapAttenuate capParent capMask) capParent = true :=
  wasiCapAttenuate_subset_parent capParent capMask

example (capParent capMask1 capMask2 : Nat) :
    wasiCapSubset (wasiCapAttenuate (wasiCapAttenuate capParent capMask1) capMask2) capParent = true :=
  wasiCapAttenuate_transitive_subset capParent capMask1 capMask2

example (r : RealmWasiState) (h : realmWasiAdmit r = true) :
    RealmWasiIsolationSpec r.rimMatches r.remChainValid r.debugDisabled
      r.hostAliasCount r.wasiGranted (wasiCapAttenuate r.wasiParent r.wasiRequested)
      r.ambientFdCount :=
  realmWasi_admit_implies_isolation r h

example (r : RealmWasiState) (h : r.debugDisabled = false) :
    realmWasiAdmit r = false :=
  realmWasi_rejects_debug_enabled r h

example (r : RealmWasiState) (h : 0 < r.hostAliasCount) :
    realmWasiAdmit r = false :=
  realmWasi_rejects_host_alias r h

example (r : RealmWasiState) (h : 0 < r.ambientFdCount) :
    realmWasiAdmit r = false :=
  realmWasi_rejects_ambient_fd r h

/-! ## Lab 8 (VeriEpoch Crypto/Decentralized): C2SP Witness Quorum + EIP-7594 PeerDAS (10 Theorems) -/

example (n : Nat) : 0 < pow2Nat n :=
  pow2Nat_pos n

example {m n : Nat} (h : m ≤ n) : pow2Nat m ≤ pow2Nat n :=
  pow2Nat_mono h

example (n f t w1 w2 u : Nat)
    (hQuorum : n + f < 2 * t) (hw1 : t ≤ w1) (hw2 : t ≤ w2) (hu : u ≤ n) :
    f < quorumOverlap w1 w2 u :=
  c2sp_quorum_intersection_honest_witness n f t w1 w2 u hQuorum hw1 hw2 hu

example (d : C2spPeerDasState) (h : c2spPeerDasAdmit d = true) :
    C2spPeerDasSpec d.witnessCount d.byzantineBound d.quorumThreshold d.cosigCount
      d.leafPrefix d.nodePrefix d.prevTreeSize d.nextTreeSize
      d.consistencyValid d.dasDataCols d.dasWithheldCols d.dasSamples :=
  c2sp_admit_implies_anti_split_view_and_das d h

example (d : C2spPeerDasState) (w1 w2 u : Nat)
    (h : c2spPeerDasAdmit d = true)
    (hw1 : d.quorumThreshold ≤ w1) (hw2 : d.quorumThreshold ≤ w2) (hu : u ≤ d.witnessCount) :
    d.byzantineBound < quorumOverlap w1 w2 u :=
  c2sp_admit_quorum_overlap_honest d w1 w2 u h hw1 hw2 hu

example (num den s1 s2 : Nat)
    (hLe : s1 ≤ s2) (hBnd : peerDasEscapeBounded num den s2 = true) :
    peerDasEscapeBounded num den s1 = true :=
  peerdas_soundness_monotone_in_samples num den s1 s2 hLe hBnd

example (num den s : Nat)
    (h16 : 16 ≤ s) (hBnd : peerDasEscapeBounded num den s = true) :
    num * 65536 ≤ den :=
  peerdas_sixteen_samples_bound num den s h16 hBnd

example (d : C2spPeerDasState) (h : d.leafPrefix = d.nodePrefix) :
    c2spPeerDasAdmit d = false :=
  c2sp_rejects_domain_prefix_collision d h

example (d : C2spPeerDasState)
    (h : 2 * d.quorumThreshold ≤ d.witnessCount + d.byzantineBound) :
    c2spPeerDasAdmit d = false :=
  c2sp_rejects_underquorum d h

example (d : C2spPeerDasState) (h : d.nextTreeSize < d.prevTreeSize) :
    c2spPeerDasAdmit d = false :=
  c2sp_rejects_tree_rollback d h

/-! ## Lab 9 (VeriEpoch Learning/Teaching): Anytime-Valid e-Process RLVR + Q-Matrix ZPD (11 Theorems) -/

example (l : RlvrEProcessState) (h : l.mutantKilled = false) :
    effectiveEValue l = 0 ∧ rlvrWealthNext l = 0 ∧ rlvrEProcessAdmit l = false :=
  rlvr_unkilled_mutant_forces_zero_wealth l h

example (l : RlvrEProcessState) (h : l.kernel6Clean = false) :
    effectiveEValue l = 0 ∧ rlvrWealthNext l = 0 ∧ rlvrEProcessAdmit l = false :=
  rlvr_unclean_kernel6_forces_zero_wealth l h

example (l : RlvrEProcessState)
    (hScale : 0 < l.scale) (hW : l.wealthPrev ≤ l.scale) (hE : l.rawEValue ≤ l.scale) :
    rlvrWealthNext l ≤ l.scale :=
  rlvr_null_supermartingale_bounded_by_scale l hScale hW hE

example (l : RlvrEProcessState) (hW : l.wealthPrev ≤ l.scale) (hE : l.rawEValue ≤ l.scale) :
    rlvrEProcessAdmit l = false :=
  rlvr_null_supermartingale_never_promotes l hW hE

example (l : RlvrEProcessState) (h : rlvrEProcessAdmit l = true) :
    RlvrEProcessSpec l.verifierBacked l.mutantKilled l.kernel6Clean l.scale l.invAlpha (rlvrWealthNext l) :=
  rlvr_admit_implies_verified_threshold l h

example (t : TeachingZpdState) (h : teachingZpdAdmit t = true) :
    TeachingZpdSpec t.dagAcyclic (missingPrereqMask t) t.learnerTheta t.itemDifficulty t.zpdHalfWidth
      t.mutantRepaired t.answerNotLeaked :=
  teaching_admit_implies_prereq_and_zpd t h

example (t : TeachingZpdState) (h : 0 < missingPrereqMask t) :
    teachingZpdAdmit t = false :=
  teaching_diagnostic_blame_blocks_admit t h

example (t : TeachingZpdState) (h : t.answerNotLeaked = false) :
    teachingZpdAdmit t = false :=
  teaching_rejects_answer_leak t h

example (theta1 theta2 d1 d2 : Nat) (hTheta : theta1 ≤ theta2) (hDiff : d2 ≤ d1) :
    theta1 + d2 ≤ theta2 + d1 :=
  teaching_rasch_margin_monotone theta1 theta2 d1 d2 hTheta hDiff

example (t : TeachingZpdState) (h : t.learnerTheta + t.zpdHalfWidth < t.itemDifficulty) :
    teachingZpdAdmit t = false :=
  teaching_rejects_out_of_zpd_hard t h

example (l : RlvrEProcessState) (t : TeachingZpdState) (h : rlvrZpdMasteryAdmit l t = true) :
    RlvrEProcessSpec l.verifierBacked l.mutantKilled l.kernel6Clean l.scale l.invAlpha (rlvrWealthNext l) ∧
    TeachingZpdSpec t.dagAcyclic (missingPrereqMask t) t.learnerTheta t.itemDifficulty t.zpdHalfWidth
      t.mutantRepaired t.answerNotLeaked :=
  rlvrZpd_mastery_admit_sound l t h

/-! ## BugInjection H1–H8 Disproofs & Non-Vacuity Separations (32 Theorems) -/

example : landlockNoEscCheck (fun p => restrictSelf p.1 p.2) h1Witness = true :=
  h1_landlock_clean_safe

example : landlockNoEscCheck (fun p => buggyRestrictSelf p.1 p.2) h1Witness = false :=
  h1_landlock_buggy_escalates

example : ¬ (∀ p : Nat × Nat, landlockNoEscCheck (fun x => buggyRestrictSelf x.1 x.2) p = true) :=
  h1_landlock_disproof

example :
    landlockNoEscCheck (fun x => restrictSelf x.1 x.2) ≠
    landlockNoEscCheck (fun x => buggyRestrictSelf x.1 x.2) :=
  h1_landlock_nonvacuous

example : frostRejectsExploit frostAggregateSafe h2Witness = true :=
  h2_frost_clean_rejects

example : frostRejectsExploit buggyFrostAggregate h2Witness = false :=
  h2_frost_buggy_accepts_exploit

example : ¬ (∀ c : FrostCase, frostRejectsExploit buggyFrostAggregate c = true) :=
  h2_frost_disproof

example : frostRejectsExploit frostAggregateSafe ≠ frostRejectsExploit buggyFrostAggregate :=
  h2_frost_nonvacuous

example : mlsRejectsExploit mlsCommitSafe h3Witness = true :=
  h3_mls_clean_rejects

example : mlsRejectsExploit buggyMlsCommitSafe h3Witness = false :=
  h3_mls_buggy_accepts_exploit

example : ¬ (∀ c : MlsCommit, mlsRejectsExploit buggyMlsCommitSafe c = true) :=
  h3_mls_disproof

example : mlsRejectsExploit mlsCommitSafe ≠ mlsRejectsExploit buggyMlsCommitSafe :=
  h3_mls_nonvacuous

example : ebpfRejectsExploit ebpfAlu32AccessSafe h4Witness = true :=
  h4_ebpf_clean_rejects

example : ebpfRejectsExploit buggyEbpfAlu32AccessSafe h4Witness = false :=
  h4_ebpf_buggy_accepts_exploit

example : ¬ (∀ c : EbpfCase, ebpfRejectsExploit buggyEbpfAlu32AccessSafe c = true) :=
  h4_ebpf_disproof

example : ebpfRejectsExploit ebpfAlu32AccessSafe ≠ ebpfRejectsExploit buggyEbpfAlu32AccessSafe :=
  h4_ebpf_nonvacuous

example : bftRejectsExploit bftQuorumSafe h5Witness = true :=
  h5_bft_clean_rejects

example : bftRejectsExploit buggyBftQuorumSafe h5Witness = false :=
  h5_bft_buggy_accepts_exploit

example : ¬ (∀ c : BftCase, bftRejectsExploit buggyBftQuorumSafe c = true) :=
  h5_bft_disproof

example : bftRejectsExploit bftQuorumSafe ≠ bftRejectsExploit buggyBftQuorumSafe :=
  h5_bft_nonvacuous

example : realmRejectsExploit realmWasiAdmit h6Witness = true :=
  h6_realm_clean_rejects

example : realmRejectsExploit buggyRealmWasiAdmit h6Witness = false :=
  h6_realm_buggy_accepts_exploit

example : ¬ (∀ r : RealmWasiState, realmRejectsExploit buggyRealmWasiAdmit r = true) :=
  h6_realm_disproof

example : realmRejectsExploit realmWasiAdmit ≠ realmRejectsExploit buggyRealmWasiAdmit :=
  h6_realm_nonvacuous

example : c2spRejectsExploit c2spPeerDasAdmit h7Witness = true :=
  h7_c2sp_clean_rejects

example : c2spRejectsExploit buggyC2spPeerDasAdmit h7Witness = false :=
  h7_c2sp_buggy_accepts_exploit

example : ¬ (∀ d : C2spPeerDasState, c2spRejectsExploit buggyC2spPeerDasAdmit d = true) :=
  h7_c2sp_disproof

example : c2spRejectsExploit c2spPeerDasAdmit ≠ c2spRejectsExploit buggyC2spPeerDasAdmit :=
  h7_c2sp_nonvacuous

example : rlvrZpdRejectsExploit rlvrZpdMasteryAdmit h8Witness = true :=
  h8_rlvr_clean_rejects

example : rlvrZpdRejectsExploit buggyRlvrZpdAdmit h8Witness = false :=
  h8_rlvr_buggy_accepts_exploit

example : ¬ (∀ c : RlvrZpdCase, rlvrZpdRejectsExploit buggyRlvrZpdAdmit c = true) :=
  h8_rlvr_disproof

example : rlvrZpdRejectsExploit rlvrZpdMasteryAdmit ≠ rlvrZpdRejectsExploit buggyRlvrZpdAdmit :=
  h8_rlvr_nonvacuous

example : vwcPqPcsRejectsExploit pqPcsTransitionAdmit h9Witness = true :=
  h9_vwc_clean_rejects

example : vwcPqPcsRejectsExploit mutantM03CryptoAcceptIncompleteChunks h9Witness = false :=
  h9_vwc_buggy_accepts_exploit

example :
    ¬ (∀ c : VwcPqPcsCase, vwcPqPcsRejectsExploit mutantM03CryptoAcceptIncompleteChunks c = true) :=
  h9_vwc_disproof

example :
    vwcPqPcsRejectsExploit pqPcsTransitionAdmit ≠
    vwcPqPcsRejectsExploit mutantM03CryptoAcceptIncompleteChunks :=
  h9_vwc_nonvacuous

/-! ## Lab 6: GAR (arXiv:2510.11769) & Reflected Fenchel-Young Calibration (arXiv:2612.30058) (22 Theorems) -/

example (r : GarRound) (h : r.verdict ≠ .accept) :
    garProverMastery r = 0 ∧ garComposerReward r = 0 :=
  gar_zero_credit_without_kernel_accept r h

example (r : GarRound) (h : r.verdict = .sorryDetected) :
    garProverMastery r = 0 ∧ garComposerReward r = 0 :=
  gar_sorry_detected_zero_credit r h

example (r : GarRound) :
    garProverMastery r ≤ r.maxReward ∧ garComposerReward r ≤ r.maxReward :=
  gar_reward_clamped_in_band r

example (t1 t2 : ComposedTask) (fid : Nat) (r : GarRound)
    (ht1 : taskValid t1 = true) (ht2 : taskValid t2 = true)
    (hr : r.task = fuseTasks t1 t2 fid) :
    taskValid r.task = true ∧
    r.task.nonVacuous = true ∧
    t1.difficulty ≤ r.task.difficulty ∧
    t2.difficulty ≤ r.task.difficulty ∧
    max t1.difficulty t2.difficulty < r.task.difficulty ∧
    garProverMastery r ≤ r.maxReward ∧
    garComposerReward r ≤ r.maxReward :=
  gar_fusion_difficulty_monotone_and_bounded t1 t2 fid r ht1 ht2 hr

example (r : GarRound) :
    (garRoundAdmissible r = true → garProverMastery r + garComposerReward r = r.maxReward) ∧
    (garRoundAdmissible r = false → garProverMastery r + garComposerReward r = 0) ∧
    garProverMastery r + garComposerReward r ≤ r.maxReward :=
  gar_zero_sum_band_conservation r

example (rs : List GarRound) :
    garTotalProver rs + garTotalComposer rs ≤ garTotalBudget rs :=
  gar_multi_round_budget_conservation rs

example (inst : FyInstance) (hv : FyInstanceValid inst) :
    ratEq (reflectedFyScore inst) (reflectedFyGap3 inst) ∧
    ratNonNeg (reflectedFyGap3 inst) ∧
    ratNonNeg (reflectedFyScore inst) :=
  reflected_fy_three_gap_identity_and_nonneg inst hv

example (inst : FyInstance) (hv : FyInstanceValid inst) :
    ratLe (fyPrimalGap inst) (reflectedFyScore inst) ∧
    ratLe (fyDualGap inst) (reflectedFyScore inst) ∧
    ratLe (fyReflectionTerm inst) (reflectedFyScore inst) :=
  reflected_fy_score_dominates_each_gap inst hv

example (theta thetaHat : RatQ) :
    ratEq (reflectedParam theta thetaHat ⟨2, 1⟩)
          (ratSub (ratScaleInt 2 thetaHat) theta) :=
  reflected_fy_spo_plus_symmetric_lambda2 theta thetaHat

example :
    ratLeB (quadFyGap ⟨12, 1⟩ ⟨2, 1⟩) ⟨2, 1⟩ = true ∧
    ratLeB (quadFyGap ⟨12, 1⟩ ⟨7, 4⟩) ⟨2, 1⟩ = false ∧
    ratLeB (quadReflectedScore2 ⟨12, 1⟩) ⟨2, 1⟩ = false ∧
    ratLeB (quadReflectedScore2 ⟨9, 10⟩) ⟨2, 1⟩ = true ∧
    ratLeB (quadFyGap ⟨9, 10⟩ ⟨7, 4⟩) ⟨17, 32⟩ = true ∧
    ratLeB (quadFyGap ⟨4, 1⟩ ⟨7, 4⟩) ⟨17, 32⟩ = true ∧
    ratLeB (quadFyGap ⟨9, 10⟩ ⟨2, 1⟩) ⟨17, 32⟩ = false :=
  reflected_fy_cures_naive_self_centering_witness

example (theta : RatQ) (hv : ratValid theta) (hin : ratLe (quadReflectedScore2 theta) ⟨2, 1⟩) :
    ratLe (quadFyGap theta ⟨7, 4⟩) ⟨17, 32⟩ :=
  reflected_fy_universal_refinement_bound theta hv hin

example (n k alphaNum alphaDen : Nat)
    (h : splitConformalCoverageOk n k alphaNum alphaDen = true) :
    1 ≤ n ∧
    1 ≤ alphaDen ∧
    alphaNum ≤ alphaDen ∧
    k ≤ n ∧
    (n + 1 - k) * alphaDen ≥ (n + 1) * (alphaDen - alphaNum) ∧
    k * alphaDen ≤ (n + 1) * alphaNum ∧
    ratLe ⟨((alphaDen - alphaNum : Nat) : Int), alphaDen⟩
          ⟨((n + 1 - k : Nat) : Int), n + 1⟩ :=
  split_conformal_finite_sample_coverage_bound n k alphaNum alphaDen h

example (n k1 k2 alphaNum alphaDen : Nat)
    (hle : k1 ≤ k2) (h : splitConformalCoverageOk n k2 alphaNum alphaDen = true) :
    splitConformalCoverageOk n k1 alphaNum alphaDen = true :=
  split_conformal_monotone_in_k n k1 k2 alphaNum alphaDen hle h

example (n k alphaNum alphaDen : Nat)
    (hk : k ≤ n) (han : alphaNum ≤ alphaDen)
    (hexcess : (n + 1) * alphaNum < k * alphaDen) :
    splitConformalCoverageOk n k alphaNum alphaDen = false :=
  split_conformal_rejects_excess_tail n k alphaNum alphaDen hk han hexcess

example :
    garRoundAdmissible validGarRound = true ∧
    garRoundSafe validGarRound = true ∧
    garProverMastery validGarRound = 60 ∧
    garComposerReward validGarRound = 40 :=
  nonvac_gar_admissible_round

example :
    taskValid (fuseTasks validGarTask1 validGarTask2 201) = true ∧
    (fuseTasks validGarTask1 validGarTask2 201).difficulty = 5 :=
  nonvac_gar_fused_task

example :
    reflectedFyCalibrated validFyInstance ⟨2, 1⟩ = true ∧
    ratEqB (reflectedFyScore validFyInstance) (reflectedFyGap3 validFyInstance) = true ∧
    ratEqB (reflectedFyScore validFyInstance) ⟨3, 2⟩ = true :=
  nonvac_reflected_fy_instance

example :
    splitConformalCoverageOk 19 2 1 10 = true ∧
    splitConformalCoverageOk 9 1 1 20 = false :=
  nonvac_split_conformal_calibrated

example :
    garProverMastery m01SorryWitness = 0 ∧
    buggyGarProverMasteryM01 m01SorryWitness = 50 ∧
    ¬ (∀ r : GarRound, r.verdict = .sorryDetected → buggyGarProverMasteryM01 r = 0) :=
  disproof_m01_gar_credit_on_sorry

example :
    garProverMastery m02OverflowWitness = 100 ∧
    buggyGarProverMasteryM02 m02OverflowWitness = 250 ∧
    ¬ (∀ r : GarRound, buggyGarProverMasteryM02 r ≤ r.maxReward) :=
  disproof_m02_gar_unclamped_reward

example :
    ratEqB (reflectedFyScore m03ReflectionWitness) (reflectedFyGap3 m03ReflectionWitness) = true ∧
    ratEqB (reflectedFyScore m03ReflectionWitness) (buggyReflectedFyGap3M03 m03ReflectionWitness) = false ∧
    ¬ (∀ inst : FyInstance,
        ratEqB (reflectedFyScore inst) (reflectedFyGap3 inst) = true →
        ratEqB (reflectedFyScore inst) (buggyReflectedFyGap3M03 inst) = true) :=
  disproof_m03_rfy_dropped_reflection

example :
    splitConformalCoverageOk 9 1 1 20 = false ∧
    buggySplitConformalM04 9 1 1 20 = true ∧
    ¬ (∀ n k aN aD : Nat,
        buggySplitConformalM04 n k aN aD = true →
        splitConformalCoverageOk n k aN aD = true) :=
  disproof_m04_split_conformal_weakened_denom

/-! ## Lab 10: VeriWorldControl Six-Pillar Synthesis × Kernel #6 (12 Theorems) -/

example (st : OsCapState) (allowMask reqMask i : Nat)
    (hBit : bitAt (bitAnd16 st.capMask allowMask) i = true)
    (hExh : st.maxRetries ≤ st.denials + 1) :
    bitAt st.capMask i = true ∧
    bitAt allowMask i = true ∧
    canExecuteSideEffect (applyCapRewrite st allowMask true) reqMask = false ∧
    (applyRuntimeRollback st).liveRoot = st.cleanRoot ∧
    (applyRuntimeRollback st).dirtyCaps = 0 ∧
    (applyRuntimeRollback st).halted = true :=
  vwc_os_cap_attenuation_and_exhaustion_halt st allowMask reqMask i hBit hExh

example (st : OsCapState) (allowMask reqMask : Nat)
    (h : osSafeAdmit st allowMask reqMask = true) :
    st.halted = false ∧
    0 < st.maxRetries ∧
    st.denials < st.maxRetries ∧
    0 < st.cleanRoot ∧
    st.liveRoot = st.cleanRoot ∧
    st.dirtyCaps = 0 :=
  vwc_os_safe_admit_sound st allowMask reqMask h

example (st : PqPcsState) (msgEpoch : Nat)
    (hQuantum : st.dhCompromisedByQuantum = true)
    (hStolen : st.priorStateStolen = true)
    (hAdvKnows : st.advKnowsKey = true)
    (hAdmit : pqPcsTransitionAdmit st msgEpoch = true) :
    (advanceChunkedKemRatchet st msgEpoch).advKnowsKey = false ∧
    (advanceChunkedKemRatchet st msgEpoch).priorStateStolen = false ∧
    (advanceChunkedKemRatchet st msgEpoch).epoch = st.epoch + 1 :=
  vwc_crypto_pq_pcs_heals_quantum_compromise st msgEpoch hQuantum hStolen hAdvKnows hAdmit

example (st : PqPcsState) (msgEpoch : Nat)
    (hBad : st.chunksReceived < st.chunksTotal ∨ msgEpoch ≤ st.epoch ∨ st.oldSlotZeroized = false) :
    pqPcsTransitionAdmit st msgEpoch = false ∧
    advanceChunkedKemRatchet st msgEpoch = st :=
  vwc_crypto_pq_pcs_rejects_incomplete_or_replay st msgEpoch hBad

example (st1 st2 : PqcTLogState)
    (h1 : pqcTLogAdmit st1 = true)
    (h2 : pqcTLogAdmit st2 = true)
    (hSameF : st1.maxByzantine = st2.maxByzantine) :
    1 ≤ honestQuorumOverlap st1.validatorCount st1.maxByzantine st1.witnessCount st2.witnessCount ∧
    st1.leafDigestBytes < st1.pqcSigBytes ∧
    st1.duplicateWitnesses = 0 ∧
    st1.prefixConsistent = true :=
  vwc_decent_pqc_tlog_quorum_and_compression st1 st2 h1 h2 hSameF

example (st : PqcTLogState)
    (hBad : 0 < st.duplicateWitnesses ∨ st.prefixConsistent = false) :
    pqcTLogAdmit st = false :=
  vwc_decent_pqc_tlog_rejects_dup_or_equivocation st hBad

example (st : ClsRsiState)
    (h : clsRsiDualAdmit st = true) :
    st.wakeRegressions < st.wakeFixes ∧
    st.mdlAfter + st.penaltyAfter < st.mdlBefore + st.penaltyBefore ∧
    st.anchorBefore ≤ st.anchorAfter ∧
    0 < st.anchorBefore :=
  vwc_learning_cls_rsi_dual_mdl_and_anchor st h

example (st : WorldModelTutorState)
    (h : worldModelTutorAdmit st = true) :
    st.errorMeasureAfter + 1 ≤ st.errorMeasureBefore ∧
    stepWorldModelBudget st + 1 = st.stepsRemaining ∧
    0 < st.hintLevel ∧
    st.hintLevel < st.fullProofLevel ∧
    st.answerLeaked = false :=
  vwc_teaching_world_model_zpd_no_leak st h

example (art : OssC3AArtifact)
    (h : ossC3AAdmit art = true) :
    0 < art.buildHashA ∧
    art.buildHashA = art.buildHashB ∧
    art.sorryCount = 0 ∧
    art.customAxiomCount = 0 ∧
    art.nativeDecideCount = 0 ∧
    art.comparatorPinned = true :=
  vwc_oss_c3a_reproducible_zero_sorry art h

example (b : VeriWorldBundle)
    (h : veriWorldControlAdmit b = true) :
    (b.os.halted = false ∧ b.os.dirtyCaps = 0 ∧ b.os.liveRoot = b.os.cleanRoot) ∧
    ((advanceChunkedKemRatchet b.crypto b.msgEpoch).advKnowsKey = false ∧
      (advanceChunkedKemRatchet b.crypto b.msgEpoch).epoch = b.crypto.epoch + 1) ∧
    (b.decent.leafDigestBytes = 32 ∧ b.decent.leafDigestBytes < b.decent.pqcSigBytes ∧
      b.decent.duplicateWitnesses = 0 ∧
      1 ≤ honestQuorumOverlap b.decent.validatorCount b.decent.maxByzantine
        b.decent.witnessCount b.decent.witnessCount) ∧
    (b.learning.wakeRegressions < b.learning.wakeFixes ∧
      b.learning.mdlAfter + b.learning.penaltyAfter < b.learning.mdlBefore + b.learning.penaltyBefore ∧
      b.learning.anchorBefore ≤ b.learning.anchorAfter) ∧
    (b.teaching.errorMeasureAfter < b.teaching.errorMeasureBefore ∧
      b.teaching.hintLevel < b.teaching.fullProofLevel ∧
      b.teaching.answerLeaked = false) ∧
    (0 < b.oss.buildHashA ∧ b.oss.buildHashA = b.oss.buildHashB ∧
      b.oss.sorryCount = 0 ∧ b.oss.customAxiomCount = 0 ∧ b.oss.nativeDecideCount = 0) :=
  vwc_six_pillar_master_sound b h

example (b : VeriWorldBundle)
    (inp : QedLeafInputs)
    (env : List DeclNode)
    (roots : List Nat) (fuel : Nat) (f : Nat → List Nat)
    (hAdmit : veriWorldTrustedClosureAdmit b inp = true)
    (hClosZero : countSmuggled env false (stmtClosure env roots fuel) = 0) :
    (b.os.halted = false ∧ b.os.dirtyCaps = 0 ∧ b.os.liveRoot = b.os.cleanRoot) ∧
    ((advanceChunkedKemRatchet b.crypto b.msgEpoch).advKnowsKey = false ∧
      (advanceChunkedKemRatchet b.crypto b.msgEpoch).epoch = b.crypto.epoch + 1) ∧
    (b.decent.leafDigestBytes = 32 ∧ b.decent.duplicateWitnesses = 0) ∧
    (b.learning.wakeRegressions < b.learning.wakeFixes ∧
      b.learning.anchorBefore ≤ b.learning.anchorAfter) ∧
    (b.teaching.errorMeasureAfter < b.teaching.errorMeasureBefore ∧
      b.teaching.answerLeaked = false) ∧
    (b.oss.buildHashA = b.oss.buildHashB ∧ b.oss.sorryCount = 0 ∧
      b.oss.customAxiomCount = 0 ∧ b.oss.nativeDecideCount = 0) ∧
    (inp.smuggledCount = 0 ∧ inp.axiomStubs = 0 ∧
      inp.incompleteCount = 0 ∧ inp.forbiddenAxioms = 0) ∧
    (countSmuggled (replaceProofDeps f env) false
        (stmtClosure (replaceProofDeps f env) roots fuel) = 0 ∧
      ∀ id, memNat id (stmtClosure env roots fuel) = true →
        isTrustedStratum false (lookupStratum env id) = true) :=
  vwc_trusted_closure_kernel6_composition b inp env roots fuel f hAdmit hClosZero

example :
    veriWorldControlAdmit canonicalBundle = true ∧
    (∃ b : VeriWorldBundle, admitDropOs b = true ∧ veriWorldControlAdmit b = false ∧ 0 < b.os.dirtyCaps) ∧
    (∃ b : VeriWorldBundle, admitDropCrypto b = true ∧ veriWorldControlAdmit b = false ∧
      (advanceChunkedKemRatchet b.crypto b.msgEpoch).advKnowsKey = true) ∧
    (∃ b : VeriWorldBundle, admitDropDecent b = true ∧ veriWorldControlAdmit b = false ∧
      b.decent.prefixConsistent = false) ∧
    (∃ b : VeriWorldBundle, admitDropLearning b = true ∧ veriWorldControlAdmit b = false ∧
      b.learning.anchorAfter < b.learning.anchorBefore) ∧
    (∃ b : VeriWorldBundle, admitDropTeaching b = true ∧ veriWorldControlAdmit b = false ∧
      b.teaching.answerLeaked = true) ∧
    (∃ b : VeriWorldBundle, admitDropOss b = true ∧ veriWorldControlAdmit b = false ∧
      0 < b.oss.sorryCount) :=
  vwc_six_pillar_non_separable_and_canonical

/-! ## Constructive Non-Vacuity Inhabitants (ESC-05 Cure, 12 Theorems) -/

example : awardMastery true true 9200 8500 = true ∧ MasteryGateSpec true true 9200 8500 :=
  nonvac_pedagogy_mastery

example : inZpdFrontier validLearnerState validZpdLesson = true :=
  nonvac_pedagogy_zpd_ready

example :
    landlockTransitionSafe 15 7 15 3 = true ∧
    LandlockNoEscalation 15 (restrictSelf 15 (abiMaskSanitize 7 15)) :=
  nonvac_os_landlock_transition

example : frostAggregateSafe 2 3 [⟨1, true⟩, ⟨2, true⟩] true .fresh = true :=
  nonvac_crypto_frost_aggregate

example :
    mlsCommitSafe ⟨0, 1, 4, 3, true, true, true, true⟩ = true ∧
    MlsCommitSafe 0 1 4 3 true true true true :=
  nonvac_decent_mls_commit

example :
    ebpfAlu32AccessSafe validEbpfBounds 8 64 = true ∧
    validEbpfBounds.Contains 16 ∧
    alu32AddWrap 16 8 < 64 :=
  nonvac_os_ebpf_alu32_safe

example :
    bftQuorumSafe 4 1 3 3 = true ∧
    BftQuorumIntersectionSpec 4 1 3 3 ∧
    1 ≤ honestOverlapCount validBftRoster4 :=
  nonvac_decent_bft_quorum_safe

example :
    realmWasiAdmit ⟨true, true, true, 0, 255, 15, 15, 0⟩ = true ∧
    RealmWasiIsolationSpec true true true 0 15 (wasiCapAttenuate 255 15) 0 :=
  nonvac_os_realm_wasi

example :
    c2spPeerDasAdmit ⟨7, 2, 5, 5, 0, 1, 100, 120, true, 64, 16, 16, 16⟩ = true ∧
    C2spPeerDasSpec 7 2 5 5 0 1 100 120 true 64 16 16 :=
  nonvac_decent_c2sp_peerdas

example :
    rlvrZpdMasteryAdmit
      ⟨true, true, true, 1000000, 20, 4000000, 5000000⟩
      ⟨true, 7, 15, 500, 510, 50, true, true⟩ = true ∧
    RlvrEProcessSpec true true true 1000000 20 (rlvrWealthNext ⟨true, true, true, 1000000, 20, 4000000, 5000000⟩) ∧
    TeachingZpdSpec true (missingPrereqMask ⟨true, 7, 15, 500, 510, 50, true, true⟩) 500 510 50 true true :=
  nonvac_learning_rlvr_zpd

example :
    veriWorldControlAdmit canonicalBundle = true ∧
    (advanceChunkedKemRatchet canonicalBundle.crypto canonicalBundle.msgEpoch).advKnowsKey = false ∧
    canonicalBundle.decent.leafDigestBytes < canonicalBundle.decent.pqcSigBytes ∧
    canonicalBundle.teaching.answerLeaked = false :=
  nonvac_veriworld_control

example :
    ConstellationCore.CoopPoolReciprocity.v400SuperConvergenceAdmit
      ⟨256, 512, 0, true, ⟨0xA1B2, 0xA1B2, true, true, 120, 0, false⟩,
       4, 100, 20, 1000, 100, [30, 30, 40],
       70, 85, 3, 1, 2, 10, 0,
       ⟨52, 52, 0, 0, 0, 0, 0, 1, 10, 1, 1⟩,
       ⟨true, true, 0, 0, 0, false, 0⟩⟩ = true :=
  nonvac_decent_coop_proof_pool

example :
    ConstellationCore.CertKernelMPC.osCaseAdmit
      ⟨true, 15, 4096, 65536, 15, 5, 5, 2,
       [⟨1, 1, 15, true⟩, ⟨2, 1, 7, true⟩, ⟨3, 2, 5, true⟩],
       ⟨0, 4096⟩, ⟨0, 2048⟩, ⟨2048, 2048⟩⟩ = true ∧
    ConstellationCore.CertKernelMPC.cryptoSpdzAdmit
      ⟨7, 11, 77, 13, 19, 1234567, 247,
       (1234567 * 247) % ConstellationCore.CertKernelMPC.M61,
       true, true, true, 9001, 9001⟩ = true ∧
    ConstellationCore.CertKernelMPC.decentEconAdmit
      ⟨100, 120, 80, 20, 500, 50, 1, 4⟩ = true :=
  nonvac_cert_mpc_cdt

example :
    ConstellationCore.RealCodeCvePedagogy.realCodeCveSessionAdmit
      ConstellationCore.RealCodeCvePedagogy.canonicalLab10Attempt
      ConstellationCore.RealCodeCvePedagogy.canonicalLab10Schedule = true ∧
    ConstellationCore.RealCodeCvePedagogy.RealCodeCveSessionSpec
      ConstellationCore.RealCodeCvePedagogy.canonicalLab10Attempt
      ConstellationCore.RealCodeCvePedagogy.canonicalLab10Schedule :=
  nonvac_real_code_cve_pedagogy

example :
    ConstellationCore.ProofCarryingExecKernel.pcekBundleAdmit
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle = true ∧
    ConstellationCore.ProofCarryingExecKernel.pcekTeachingCredit
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.teaching = 15 ∧
    ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.learning.stabAfterBps = 1849 :=
  nonvac_pcek_lab14

example :
    ConstellationCore.ProofCarryingPqcAttest.pqcMasterBundleAdmit
      ConstellationCore.ProofCarryingPqcAttest.canonicalPqcMasterBundle = true ∧
    ConstellationCore.ProofCarryingPqcAttest.pqcAttestAdmit
      ConstellationCore.ProofCarryingPqcAttest.canonicalPqcAttestState = true :=
  nonvac_pqc_attest_lab15

example :
    MasteryGateSpec true true 9200 8500 ∧
    inZpdFrontier validLearnerState validZpdLesson = true ∧
    landlockTransitionSafe 15 7 15 3 = true ∧
    frostAggregateSafe 2 3 [⟨1, true⟩, ⟨2, true⟩] true .fresh = true ∧
    mlsCommitSafe ⟨0, 1, 4, 3, true, true, true, true⟩ = true ∧
    ebpfAlu32AccessSafe validEbpfBounds 8 64 = true ∧
    bftQuorumSafe 4 1 3 3 = true ∧
    garRoundSafe validGarRound = true ∧
    realmWasiAdmit ⟨true, true, true, 0, 255, 15, 15, 0⟩ = true ∧
    c2spPeerDasAdmit ⟨7, 2, 5, 5, 0, 1, 100, 120, true, 64, 16, 16, 16⟩ = true ∧
    rlvrZpdMasteryAdmit
      ⟨true, true, true, 1000000, 20, 4000000, 5000000⟩
      ⟨true, 7, 15, 500, 510, 50, true, true⟩ = true ∧
    veriWorldControlAdmit canonicalBundle = true ∧
    ConstellationCore.CoopPoolReciprocity.v400SuperConvergenceAdmit
      ⟨256, 512, 0, true, ⟨0xA1B2, 0xA1B2, true, true, 120, 0, false⟩,
       4, 100, 20, 1000, 100, [30, 30, 40],
       70, 85, 3, 1, 2, 10, 0,
       ⟨52, 52, 0, 0, 0, 0, 0, 1, 10, 1, 1⟩,
       ⟨true, true, 0, 0, 0, false, 0⟩⟩ = true ∧
    ConstellationCore.CertKernelMPC.osCaseAdmit
      ⟨true, 15, 4096, 65536, 15, 5, 5, 2,
       [⟨1, 1, 15, true⟩, ⟨2, 1, 7, true⟩, ⟨3, 2, 5, true⟩],
       ⟨0, 4096⟩, ⟨0, 2048⟩, ⟨2048, 2048⟩⟩ = true ∧
    ConstellationCore.RealCodeCvePedagogy.realCodeCveSessionAdmit
      ConstellationCore.RealCodeCvePedagogy.canonicalLab10Attempt
      ConstellationCore.RealCodeCvePedagogy.canonicalLab10Schedule = true ∧
    ConstellationCore.ProofCarryingExecKernel.pcekBundleAdmit
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle = true ∧
    ConstellationCore.ProofCarryingPqcAttest.pqcMasterBundleAdmit
      ConstellationCore.ProofCarryingPqcAttest.canonicalPqcMasterBundle = true :=
  proofdojo_nonvacuity_witness_all

/-! ## Lab 11: Decentralized Cooperative Proof-Pool Reciprocity (16 Theorems) -/

example (k work overhead : Nat) (hk : 1 ≤ k) :
    work + k * overhead < k * work ↔ k * overhead < (k - 1) * work :=
  ProofDojo.Labs.DecentCoopProofPool.coopPool_solo_dominance_breakeven_bridge k work overhead hk

example (k work overhead : Nat) :
    ConstellationCore.CoopPoolReciprocity.coopPoolBeatsSolo k work overhead = true ↔
      1 ≤ k ∧ k * overhead < (k - 1) * work :=
  ProofDojo.Labs.DecentCoopProofPool.coopPool_beats_solo_iff_bridge k work overhead

example (work overhead : Nat) :
    ConstellationCore.CoopPoolReciprocity.coopPoolBeatsSolo 1 work overhead = false :=
  ProofDojo.Labs.DecentCoopProofPool.coopPool_single_worker_never_dominates work overhead

example (k work overhead : Nat) (heq : k * overhead = (k - 1) * work) :
    ConstellationCore.CoopPoolReciprocity.coopPoolBeatsSolo k work overhead = false :=
  ProofDojo.Labs.DecentCoopProofPool.coopPool_exact_breakeven_killed k work overhead heq

example (r w1 w2 d : Nat) :
    (r * w1) / d + (r * w2) / d ≤ (r * (w1 + w2)) / d :=
  ProofDojo.Labs.DecentCoopProofPool.coopPool_sybil_two_way_invariance r w1 w2 d

example (r d : Nat) (ws : List Nat) :
    ConstellationCore.CoopPoolReciprocity.sybilSplitCredit r d ws ≤
      (r * ConstellationCore.CoopPoolReciprocity.sumWeights ws) / d :=
  ProofDojo.Labs.DecentCoopProofPool.coopPool_sybil_nway_invariance r d ws

example (r d : Nat) (ws : List Nat) (hd : 0 < d)
    (hcap : ConstellationCore.CoopPoolReciprocity.sumWeights ws ≤ d) :
    ConstellationCore.CoopPoolReciprocity.sybilSplitCredit r d ws ≤ r :=
  ProofDojo.Labs.DecentCoopProofPool.coopPool_sybil_pool_conservation r d ws hd hcap

example (rcpt : ConstellationCore.CoopPoolReciprocity.ProofReceipt)
    (h : ConstellationCore.CoopPoolReciprocity.receiptAdmitted rcpt = true) :
    rcpt.kernelVerified = true ∧ rcpt.axiomsClean = true ∧
    rcpt.taskDigest = rcpt.verifiedDigest ∧
    0 < ConstellationCore.CoopPoolReciprocity.receiptCredit rcpt :=
  ProofDojo.Labs.DecentCoopProofPool.coopPool_receipt_credit_deterministic_sound rcpt h

example (r1 r2 : ConstellationCore.CoopPoolReciprocity.ProofReceipt)
    (hk : r1.kernelVerified = r2.kernelVerified) (ha : r1.axiomsClean = r2.axiomsClean)
    (ht : r1.taskDigest = r2.taskDigest) (hv : r1.verifiedDigest = r2.verifiedDigest)
    (hb : r1.baseCredit = r2.baseCredit) :
    ConstellationCore.CoopPoolReciprocity.receiptCredit r1 =
    ConstellationCore.CoopPoolReciprocity.receiptCredit r2 :=
  ProofDojo.Labs.DecentCoopProofPool.coopPool_advisor_non_interference_receipt r1 r2 hk ha ht hv hb

example (s1 s2 : ConstellationCore.CoopPoolReciprocity.Kernel7AuditState)
    (h1 : s1.phase1PreImportPassed = s2.phase1PreImportPassed)
    (h2 : s1.phase2CompiledScanned = s2.phase2CompiledScanned)
    (h3 : s1.trustCriticalViolations = s2.trustCriticalViolations)
    (h4 : s1.forbiddenAxioms = s2.forbiddenAxioms)
    (h5 : s1.missingTargets = s2.missingTargets) :
    ConstellationCore.CoopPoolReciprocity.decideQedLeafEq1 s1 =
    ConstellationCore.CoopPoolReciprocity.decideQedLeafEq1 s2 :=
  ProofDojo.Labs.DecentCoopProofPool.coopPool_advisor_non_interference_k7 s1 s2 h1 h2 h3 h4 h5

example (rcpt : ConstellationCore.CoopPoolReciprocity.ProofReceipt) (h : rcpt.kernelVerified = false) :
    ConstellationCore.CoopPoolReciprocity.receiptCredit rcpt = 0 :=
  ProofDojo.Labs.DecentCoopProofPool.coopPool_receipt_unverified_zero_credit rcpt h

example (rcpt : ConstellationCore.CoopPoolReciprocity.ProofReceipt) (h : rcpt.axiomsClean = false) :
    ConstellationCore.CoopPoolReciprocity.receiptCredit rcpt = 0 :=
  ProofDojo.Labs.DecentCoopProofPool.coopPool_receipt_unclean_axioms_zero_credit rcpt h

example (b : ConstellationCore.CoopPoolReciprocity.V400SuperConvergenceBundle)
    (h : ConstellationCore.CoopPoolReciprocity.v400SuperConvergenceAdmit b = true) :
    (b.memUsed ≤ b.memCap ∧ b.hostWrites = 0 ∧ b.landlockRo = true) ∧
    (b.rcpt.kernelVerified = true ∧ b.rcpt.axiomsClean = true ∧
      b.rcpt.taskDigest = b.rcpt.verifiedDigest ∧
      ConstellationCore.CoopPoolReciprocity.receiptCredit b.rcpt = b.rcpt.baseCredit) ∧
    (1 ≤ b.workers ∧ b.workers * b.overhead < (b.workers - 1) * b.work ∧
      ConstellationCore.CoopPoolReciprocity.sybilSplitCredit b.rewardPool b.poolDenom b.sybilWeights ≤ b.rewardPool) ∧
    (0 < ConstellationCore.CoopPoolReciprocity.receiptCredit b.rcpt ∧ b.oldMastery ≤ b.newMastery) ∧
    (b.cltIntrinsic + b.cltExtraneous + b.cltGermane ≤ b.cltCap ∧ b.peekCount = 0) ∧
    (evalQedLeafGate b.k6Inputs = true ∧
      ConstellationCore.CoopPoolReciprocity.decideQedLeafEq1 b.k7State = .passed) :=
  ProofDojo.Labs.DecentCoopProofPool.coopPool_six_pillar_super_convergence_bridge b h

example (b : ConstellationCore.CoopPoolReciprocity.V400SuperConvergenceBundle) (hw : 1 ≤ b.hostWrites) :
    ConstellationCore.CoopPoolReciprocity.v400SuperConvergenceAdmit b = false :=
  ProofDojo.Labs.DecentCoopProofPool.coopPool_super_convergence_rejects_os_host_write_bridge b hw

example (b : ConstellationCore.CoopPoolReciprocity.V400SuperConvergenceBundle) (hu : b.rcpt.kernelVerified = false) :
    ConstellationCore.CoopPoolReciprocity.v400SuperConvergenceAdmit b = false :=
  ProofDojo.Labs.DecentCoopProofPool.coopPool_super_convergence_rejects_unverified_receipt_bridge b hu

example (b : ConstellationCore.CoopPoolReciprocity.V400SuperConvergenceBundle)
    (hbad : b.k7State.phase1PreImportPassed = false ∨ 1 ≤ b.k6Inputs.smuggledCount) :
    ConstellationCore.CoopPoolReciprocity.v400SuperConvergenceAdmit b = false :=
  ProofDojo.Labs.DecentCoopProofPool.coopPool_super_convergence_rejects_k7_or_k6_bridge b hbad

/-! ## Lab 12: CertKernelMPC OS seL4 CDT + F_{M_61} SPDZ + VCG Escrow (18 Theorems) -/

example (parentRights mask : Nat) :
    ConstellationCore.CertKernelMPC.rightsSubset
      (ConstellationCore.CertKernelMPC.cdtMintRights parentRights mask) parentRights = true :=
  ProofDojo.Labs.CertMpcCdt.cdt_mint_non_amplifying_bridge parentRights mask

example (nodes : List ConstellationCore.CertKernelMPC.CdtNode) (targetId : Nat) :
    ConstellationCore.CertKernelMPC.cdtNoDanglingAliases
      (ConstellationCore.CertKernelMPC.cdtRevoke nodes targetId) targetId = true :=
  ProofDojo.Labs.CertMpcCdt.cdt_revoke_zero_dangling_bridge nodes targetId

example (mfdAllowSealing : Bool) (sealMask payloadLen maxLen : Nat)
    (h : ConstellationCore.CertKernelMPC.memfdCodePageAdmit mfdAllowSealing sealMask payloadLen maxLen = true) :
    ConstellationCore.CertKernelMPC.memfdWritePermitted sealMask = false ∧
    ConstellationCore.CertKernelMPC.memfdResizePermitted sealMask = false ∧
    ConstellationCore.CertKernelMPC.memfdResealPermitted sealMask = false :=
  ProofDojo.Labs.CertMpcCdt.memfd_seal_immutable_bridge mfdAllowSealing sealMask payloadLen maxLen h

example (mfdAllowSealing : Bool) (sealMask payloadLen maxLen : Nat) (hlt : sealMask < 15) :
    ConstellationCore.CertKernelMPC.memfdCodePageAdmit mfdAllowSealing sealMask payloadLen maxLen = false :=
  ProofDojo.Labs.CertMpcCdt.memfd_seal_rejects_unsealed_bridge mfdAllowSealing sealMask payloadLen maxLen hlt

example (parent a b : ConstellationCore.CertKernelMPC.FrameRange)
    (hvalid : ConstellationCore.CertKernelMPC.retypeSplitValid parent a b = true) :
    a.size + b.size ≤ parent.size ∧
    ∀ addr : Nat, ConstellationCore.CertKernelMPC.inFrame addr a →
      ConstellationCore.CertKernelMPC.inFrame addr b → False :=
  ProofDojo.Labs.CertMpcCdt.retype_split_disjoint_and_conserving_bridge parent a b hvalid

example :
    ConstellationCore.CertKernelMPC.M61 = 2 ^ 61 - 1 ∧
    ConstellationCore.CertKernelMPC.m61LucasCertOk = true :=
  ProofDojo.Labs.CertMpcCdt.m61_lucas_primality_cert_bridge

example (secret partialSum : Nat) (hsec : secret < ConstellationCore.CertKernelMPC.M61) :
    ConstellationCore.CertKernelMPC.modAdd ConstellationCore.CertKernelMPC.M61
      (partialSum % ConstellationCore.CertKernelMPC.M61)
      (ConstellationCore.CertKernelMPC.closingShare ConstellationCore.CertKernelMPC.M61 secret partialSum) = secret :=
  ProofDojo.Labs.CertMpcCdt.spdz_privacy_bijection_m61_bridge secret partialSum hsec

example (a b c x y : Nat)
    (hc : c % ConstellationCore.CertKernelMPC.M61 = (a * b) % ConstellationCore.CertKernelMPC.M61) :
    ConstellationCore.CertKernelMPC.beaverEvalMod ConstellationCore.CertKernelMPC.M61 a b c x y =
      (x * y) % ConstellationCore.CertKernelMPC.M61 :=
  ProofDojo.Labs.CertMpcCdt.beaver_triple_m61_sound_bridge a b c x y hc

example (p alpha alphaInv x delta : Nat)
    (hp : 1 < p) (hunit : (alpha * alphaInv) % p = 1) (hdelta_pos : 0 < delta) (hdelta_lt : delta < p) :
    (alpha * ((x + delta) % p)) % p ≠ (alpha * x) % p :=
  ProofDojo.Labs.CertMpcCdt.spdz_mac_forgery_detected_bridge p alpha alphaInv x delta hp hunit hdelta_pos hdelta_lt

example (p alpha openedVal : Nat) :
    ConstellationCore.CertKernelMPC.spdzMacCheck p alpha openedVal ((alpha * openedVal) % p) = true :=
  ProofDojo.Labs.CertMpcCdt.spdz_mac_honest_accepts_bridge p alpha openedVal

example (pqValid classicalValid domainBound : Bool) (h1 h2 : Nat)
    (h : ConstellationCore.CertKernelMPC.hybridCombinerAdmit pqValid classicalValid domainBound h1 h2 = true) :
    pqValid = true ∧ classicalValid = true ∧ domainBound = true ∧ h1 = h2 :=
  ProofDojo.Labs.CertMpcCdt.hybrid_combiner_requires_both_bridge pqValid classicalValid domainBound h1 h2 h

example (trueVal altBid wOtherOut wOtherIn : Nat) (hle : wOtherIn ≤ wOtherOut) :
    ConstellationCore.CertKernelMPC.vcgUtilityInt trueVal altBid wOtherOut wOtherIn ≤
    ConstellationCore.CertKernelMPC.vcgUtilityInt trueVal trueVal wOtherOut wOtherIn :=
  ProofDojo.Labs.CertMpcCdt.vcg_clarke_pivot_dsic_bridge trueVal altBid wOtherOut wOtherIn hle

example (trueVal wOtherOut wOtherIn : Nat) :
    0 ≤ ConstellationCore.CertKernelMPC.vcgUtilityInt trueVal trueVal wOtherOut wOtherIn :=
  ProofDojo.Labs.CertMpcCdt.vcg_clarke_pivot_ir_bridge trueVal wOtherOut wOtherIn

example (bid wOtherOut wOtherIn : Nat)
    (hw : ConstellationCore.CertKernelMPC.vcgWins bid wOtherOut wOtherIn = true) :
    ConstellationCore.CertKernelMPC.vcgPayment bid wOtherOut wOtherIn ≤ bid :=
  ProofDojo.Labs.CertMpcCdt.vcg_payment_bounded_by_bid_bridge bid wOtherOut wOtherIn hw

example (bond bribe pNum pDen : Nat)
    (hsafe : ConstellationCore.CertKernelMPC.escrowBondSafe bond bribe pNum pDen = true) :
    ConstellationCore.CertKernelMPC.escrowDishonestNetScaled bond bribe pNum pDen < 0 :=
  ProofDojo.Labs.CertMpcCdt.escrow_unique_honest_equilibrium_bridge bond bribe pNum pDen hsafe

example (goalsFinal : Nat) (kernelVerified : Bool)
    (eNum eDen alphaNum alphaDen : Nat)
    (m : ConstellationCore.CertKernelMPC.MasteryClaim)
    (q : ConstellationCore.CertKernelMPC.QedLeafInput)
    (hBar : ConstellationCore.CertKernelMPC.worldModelAdmitProof goalsFinal kernelVerified = true)
    (hVil : ConstellationCore.CertKernelMPC.villeRejectAdmit eNum eDen alphaNum alphaDen = true)
    (hMast : ConstellationCore.CertKernelMPC.theoremGraphMasteryAdmit m = true) :
    (kernelVerified = true ∧ goalsFinal = 0) ∧
    (eDen ≤ eNum) ∧
    (ConstellationCore.CertKernelMPC.dagEdgesAcyclic m.edges = true ∧ m.prereqsDone = m.prereqsTotal ∧
      m.cexMutantCaught = true ∧ m.proofKernelVerified = true) ∧
    (ConstellationCore.CertKernelMPC.qedLeafDecide { q with advisorPassed := true } =
      ConstellationCore.CertKernelMPC.qedLeafDecide { q with advisorPassed := false }) :=
  ProofDojo.Labs.CertMpcCdt.certkernel_mpc_learning_teaching_oss_bridge
    goalsFinal kernelVerified eNum eDen alphaNum alphaDen m q hBar hVil hMast

example (b : ConstellationCore.CertKernelMPC.SixPillarBundle)
    (h : ConstellationCore.CertKernelMPC.sixPillarGate b = true) :
    ConstellationCore.CertKernelMPC.memfdWritePermitted b.os.sealMask = false ∧
    ConstellationCore.CertKernelMPC.memfdResizePermitted b.os.sealMask = false ∧
    ConstellationCore.CertKernelMPC.memfdResealPermitted b.os.sealMask = false ∧
    b.os.childFrameA.size + b.os.childFrameB.size ≤ b.os.parentFrame.size ∧
    ConstellationCore.CertKernelMPC.cdtNoDanglingAliases
      (ConstellationCore.CertKernelMPC.cdtRevoke b.os.cdtNodes b.os.revokeTarget) b.os.revokeTarget = true ∧
    ConstellationCore.CertKernelMPC.m61LucasCertOk = true ∧
    b.crypto.pqValid = true ∧
    b.crypto.classicalValid = true ∧
    b.crypto.pqTranscriptHash = b.crypto.classicalTranscriptHash ∧
    0 ≤ ConstellationCore.CertKernelMPC.vcgUtilityInt b.decent.trueVal b.decent.trueVal b.decent.wOtherOut b.decent.wOtherIn ∧
    ConstellationCore.CertKernelMPC.escrowDishonestNetScaled b.decent.bond b.decent.bribe b.decent.pNum b.decent.pDen < 0 ∧
    b.learning.goalsAfter < b.learning.goalsBefore ∧
    b.learning.proofKernelVerified = true ∧
    b.learning.goalsFinal = 0 ∧
    b.learning.eDen ≤ b.learning.eNum ∧
    b.teaching.cexMutantCaught = true ∧
    b.teaching.prereqsDone = b.teaching.prereqsTotal ∧
    ConstellationCore.CertKernelMPC.qedLeafDecide { b.qedLeaf with advisorPassed := true } =
      ConstellationCore.CertKernelMPC.GateOutcome.passed ∧
    ConstellationCore.CertKernelMPC.qedLeafDecide { b.qedLeaf with advisorPassed := false } =
      ConstellationCore.CertKernelMPC.GateOutcome.passed :=
  ProofDojo.Labs.CertMpcCdt.certkernel_mpc_six_pillar_sound_bridge b h

example :
    (ConstellationCore.CertKernelMPC.memfdCodePageAdmit true 6 256 4096 = false ∧
      ConstellationCore.CertKernelMPC.memfdWritePermitted 6 = true ∧
      ConstellationCore.CertKernelMPC.memfdResealPermitted 6 = true) ∧
    ((37 * 1) % ConstellationCore.CertKernelMPC.M61 ≠ 0 ∧
      ConstellationCore.CertKernelMPC.spdzMacCheck ConstellationCore.CertKernelMPC.M61 37 101
        ((37 * 100) % ConstellationCore.CertKernelMPC.M61) = false) ∧
    (ConstellationCore.CertKernelMPC.hybridCombinerAdmit false true true 9001 9001 = false ∧
      ConstellationCore.CertKernelMPC.hybridCombinerAdmit true false true 9001 9001 = false) ∧
    (ConstellationCore.CertKernelMPC.escrowBondSafe 100 50 1 4 = false ∧
      0 < ConstellationCore.CertKernelMPC.escrowDishonestNetScaled 100 50 1 4) :=
  ProofDojo.Labs.CertMpcCdt.certkernel_mpc_fail_closed_disproofs_bridge

/-! ## Lab 13: Real-Code CVE Pedagogy Pillar 52 (21 Theorems) -/

example (a : ConstellationCore.RealCodeCvePedagogy.CveDrillAttempt)
    (h : ConstellationCore.RealCodeCvePedagogy.cveAntiPeekOk a = true) :
    a.commitReveal.commitRound < a.commitReveal.revealRound ∧
    a.commitReveal.attemptCommitDigest = a.commitReveal.expectedCommitDigest ∧
    a.commitReveal.preCommitHintPeeks = 0 ∧
    a.commitReveal.cltLoad ≤ a.commitReveal.cltBudget ∧
    a.sorryCount = 0 ∧
    a.bugClassCode = a.expectedBugClassCode ∧
    a.pillarPatchOk = true :=
  ProofDojo.Labs.RealCodeCve.cve_anti_peek_commit_before_reveal_sound_bridge a h

example (a : ConstellationCore.RealCodeCvePedagogy.CveDrillAttempt)
    (hpeek : 0 < a.commitReveal.preCommitHintPeeks) :
    ConstellationCore.RealCodeCvePedagogy.cveAntiPeekOk a = false ∧
    ConstellationCore.RealCodeCvePedagogy.cveAwardedMastery a = 0 :=
  ProofDojo.Labs.RealCodeCve.cve_anti_peek_rejects_hint_peek_bridge a hpeek

example (a : ConstellationCore.RealCodeCvePedagogy.CveDrillAttempt) (hsorry : 0 < a.sorryCount) :
    ConstellationCore.RealCodeCvePedagogy.cveAntiPeekOk a = false ∧
    ConstellationCore.RealCodeCvePedagogy.cveAwardedMastery a = 0 :=
  ProofDojo.Labs.RealCodeCve.cve_anti_peek_rejects_sorry_bridge a hsorry

example (a : ConstellationCore.RealCodeCvePedagogy.CveDrillAttempt)
    (hne : a.bugClassCode ≠ a.expectedBugClassCode) :
    ConstellationCore.RealCodeCvePedagogy.cveAntiPeekOk a = false ∧
    ConstellationCore.RealCodeCvePedagogy.cveAwardedMastery a = 0 :=
  ProofDojo.Labs.RealCodeCve.cve_anti_peek_rejects_wrong_bug_class_bridge a hne

example (a : ConstellationCore.RealCodeCvePedagogy.CveDrillAttempt)
    (hno : a.commitReveal.mutantKilled = false) :
    ConstellationCore.RealCodeCvePedagogy.cveAwardedMastery a = 0 :=
  ProofDojo.Labs.RealCodeCve.cve_mastery_zero_without_mutant_kill_bridge a hno

example (a : ConstellationCore.RealCodeCvePedagogy.CveDrillAttempt) :
    ConstellationCore.RealCodeCvePedagogy.cveAwardedMastery a ≤ a.commitReveal.maxMasteryDelta :=
  ProofDojo.Labs.RealCodeCve.cve_mastery_bounded_by_cap_bridge a

example (calN alphaNum alphaDen : Nat) (hden : 1 ≤ alphaDen) :
    (alphaDen - alphaNum) * (calN + 1) ≤
      ConstellationCore.RealCodeCvePedagogy.conformalMinCovered calN alphaNum alphaDen * alphaDen :=
  ProofDojo.Labs.RealCodeCve.conformal_ceil_coverage_ge_target_bridge calN alphaNum alphaDen hden

example (s : ConstellationCore.RealCodeCvePedagogy.OuterFringeSchedule)
    (h : ConstellationCore.RealCodeCvePedagogy.outerFringeZpdAdmit s = true) :
    ConstellationCore.RealCodeCvePedagogy.fringeMissingPrereqs s = 0 ∧
    0 < s.targetSkillBit ∧
    ConstellationCore.RealCodeCvePedagogy.fringeTargetMastered s = 0 ∧
    (s.alphaDen - s.alphaNum) * (s.calN + 1) ≤
      ConstellationCore.RealCodeCvePedagogy.conformalMinCovered s.calN s.alphaNum s.alphaDen * s.alphaDen ∧
    s.zpdMinBps ≤ s.pLoBps ∧ s.pLoBps ≤ s.pHatBps ∧ s.pHatBps ≤ s.pHiBps ∧ s.pHiBps ≤ s.zpdMaxBps :=
  ProofDojo.Labs.RealCodeCve.outer_fringe_schedule_sound_bridge s h

example (s : ConstellationCore.RealCodeCvePedagogy.OuterFringeSchedule)
    (hmiss : 0 < ConstellationCore.RealCodeCvePedagogy.fringeMissingPrereqs s) :
    ConstellationCore.RealCodeCvePedagogy.outerFringeZpdAdmit s = false :=
  ProofDojo.Labs.RealCodeCve.outer_fringe_rejects_missing_prereq_bridge s hmiss

example (s : ConstellationCore.RealCodeCvePedagogy.OuterFringeSchedule)
    (hmast : 0 < ConstellationCore.RealCodeCvePedagogy.fringeTargetMastered s) :
    ConstellationCore.RealCodeCvePedagogy.outerFringeZpdAdmit s = false :=
  ProofDojo.Labs.RealCodeCve.outer_fringe_rejects_already_mastered_bridge s hmast

example (ringEntries headIdx tailIdx capLen capTag : Nat)
    (h : ConstellationCore.RealCodeCvePedagogy.ioUringCheriOk ringEntries headIdx tailIdx capLen capTag = true) :
    1 ≤ ringEntries ∧ headIdx < ringEntries ∧ tailIdx < ringEntries ∧ capTag = 1 ∧ tailIdx < capLen :=
  ProofDojo.Labs.RealCodeCve.ioUring_cheri_admit_sound_bridge ringEntries headIdx tailIdx capLen capTag h

example (ringEntries headIdx tailIdx capLen capTag : Nat) (hbad : capTag ≠ 1) :
    ConstellationCore.RealCodeCvePedagogy.ioUringCheriOk ringEntries headIdx tailIdx capLen capTag = false :=
  ProofDojo.Labs.RealCodeCve.ioUring_cheri_rejects_bad_tag_bridge ringEntries headIdx tailIdx capLen capTag hbad

example (parentHashOk ratchetMono : Bool) (zombieLeaves epochPrev epochNext : Nat)
    (h : ConstellationCore.RealCodeCvePedagogy.openMlsTreeKemOk parentHashOk ratchetMono zombieLeaves epochPrev epochNext = true) :
    parentHashOk = true ∧ ratchetMono = true ∧ zombieLeaves = 0 ∧ epochNext = epochPrev + 1 :=
  ProofDojo.Labs.RealCodeCve.openMls_treekem_admit_sound_bridge parentHashOk ratchetMono zombieLeaves epochPrev epochNext h

example (parentHashOk ratchetMono : Bool) (zombieLeaves epochPrev epochNext : Nat) (hz : 0 < zombieLeaves) :
    ConstellationCore.RealCodeCvePedagogy.openMlsTreeKemOk parentHashOk ratchetMono zombieLeaves epochPrev epochNext = false :=
  ProofDojo.Labs.RealCodeCve.openMls_treekem_rejects_zombie_bridge parentHashOk ratchetMono zombieLeaves epochPrev epochNext hz

example (n f q1 q2 overlap leafTag innerTag : Nat) (payload leftHash rightHash : List Nat)
    (h : ConstellationCore.RealCodeCvePedagogy.cometBftQuorumMerkleOk n f q1 q2 leafTag innerTag = true)
    (hInc : q1 + q2 ≤ n + overlap) :
    f < overlap ∧ leafTag = 0 ∧ innerTag = 1 ∧
    (0 : Nat) :: payload ≠ (1 : Nat) :: (leftHash ++ rightHash) :=
  ProofDojo.Labs.RealCodeCve.cometBft_quorum_merkle_sound_bridge n f q1 q2 overlap leafTag innerTag payload leftHash rightHash h hInc

example (t1 t2 ret1Bps ret2Bps stabBps minStabBps maxStabBps : Nat)
    (h : ConstellationCore.RealCodeCvePedagogy.fsrsRetrievabilityOk t1 t2 ret1Bps ret2Bps stabBps minStabBps maxStabBps = true) :
    t1 ≤ t2 ∧ ret2Bps ≤ ret1Bps ∧ ret1Bps ≤ 10000 ∧ 1 ≤ minStabBps ∧ minStabBps ≤ stabBps ∧ stabBps ≤ maxStabBps :=
  ProofDojo.Labs.RealCodeCve.fsrs_retrievability_mono_sound_bridge t1 t2 ret1Bps ret2Bps stabBps minStabBps maxStabBps h

example (prevVer newVer tsExpiry nowTime : Nat) (shaPinned : Bool)
    (h : ConstellationCore.RealCodeCvePedagogy.tufSnapshotPinOk prevVer newVer tsExpiry nowTime shaPinned = true) :
    shaPinned = true ∧ prevVer < newVer ∧ nowTime < tsExpiry :=
  ProofDojo.Labs.RealCodeCve.tuf_snapshot_pin_sound_bridge prevVer newVer tsExpiry nowTime shaPinned h

example (prevVer newVer tsExpiry nowTime : Nat) (shaPinned : Bool) (hroll : newVer ≤ prevVer) :
    ConstellationCore.RealCodeCvePedagogy.tufSnapshotPinOk prevVer newVer tsExpiry nowTime shaPinned = false :=
  ProofDojo.Labs.RealCodeCve.tuf_snapshot_rejects_rollback_bridge prevVer newVer tsExpiry nowTime shaPinned hroll

example (a : ConstellationCore.RealCodeCvePedagogy.CveDrillAttempt)
    (s : ConstellationCore.RealCodeCvePedagogy.OuterFringeSchedule)
    (h : ConstellationCore.RealCodeCvePedagogy.realCodeCveSessionAdmit a s = true) :
    ConstellationCore.RealCodeCvePedagogy.RealCodeCveSessionSpec a s :=
  ProofDojo.Labs.RealCodeCve.realCodeCveLab_full_admit_sound_bridge a s h

example (a : ConstellationCore.RealCodeCvePedagogy.CveDrillAttempt)
    (s : ConstellationCore.RealCodeCvePedagogy.OuterFringeSchedule) (inp : QedLeafInputs)
    (h : ConstellationCore.RealCodeCvePedagogy.realCodeCveTrustedReleaseAdmit a s inp = true) :
    ConstellationCore.RealCodeCvePedagogy.RealCodeCveSessionSpec a s ∧
    inp.smuggledCount = 0 ∧ inp.axiomStubs = 0 ∧
    inp.incompleteCount = 0 ∧ inp.forbiddenAxioms = 0 :=
  ProofDojo.Labs.RealCodeCve.realCodeCve_trusted_release_sound_bridge a s inp h

example :
    ConstellationCore.RealCodeCvePedagogy.realCodeCveSessionAdmit
      ConstellationCore.RealCodeCvePedagogy.canonicalLab10Attempt
      ConstellationCore.RealCodeCvePedagogy.canonicalLab10Schedule = true ∧
    ConstellationCore.RealCodeCvePedagogy.cveAwardedMastery
      ConstellationCore.RealCodeCvePedagogy.canonicalLab10Attempt = 15 ∧
    ConstellationCore.RealCodeCvePedagogy.ioUringCheriOk 64 2 5 32 1 = true ∧
    ConstellationCore.RealCodeCvePedagogy.openMlsTreeKemOk true true 0 7 8 = true ∧
    ConstellationCore.RealCodeCvePedagogy.cometBftQuorumMerkleOk 7 2 5 5 0 1 = true ∧
    ConstellationCore.RealCodeCvePedagogy.fsrsRetrievabilityOk 3 7 8800 7900 1400 100 36500 = true ∧
    ConstellationCore.RealCodeCvePedagogy.tufSnapshotPinOk 11 12 2000 1500 true = true :=
  ProofDojo.Labs.RealCodeCve.nonvac_lab13_real_code_cve_session_bridge

/-! ## BugInjection H10-H12 Disproofs & Non-Vacuity Separations (12 Theorems) -/

example : coopSybilNoAmplifyCheck ConstellationCore.CoopPoolReciprocity.sybilSplitCredit h10Witness = true :=
  h10_coop_sybil_clean_holds

example : coopSybilNoAmplifyCheck buggySybilSplitCredit h10Witness = false :=
  h10_coop_sybil_buggy_amplifies

example : ¬ (∀ c : CoopSybilCase, coopSybilNoAmplifyCheck buggySybilSplitCredit c = true) :=
  h10_coop_sybil_disproof

example : coopSybilNoAmplifyCheck ConstellationCore.CoopPoolReciprocity.sybilSplitCredit ≠
    coopSybilNoAmplifyCheck buggySybilSplitCredit :=
  h10_coop_sybil_nonvacuous

example : memfdRejectsUnsealedExploit ConstellationCore.CertKernelMPC.memfdCodePageAdmit h11Witness = true :=
  h11_cert_mpc_clean_rejects

example : memfdRejectsUnsealedExploit buggyMemfdCodePageAdmit h11Witness = false :=
  h11_cert_mpc_buggy_accepts_exploit

example : ¬ (∀ c : MemfdSealCase, memfdRejectsUnsealedExploit buggyMemfdCodePageAdmit c = true) :=
  h11_cert_mpc_disproof

example : memfdRejectsUnsealedExploit ConstellationCore.CertKernelMPC.memfdCodePageAdmit ≠
    memfdRejectsUnsealedExploit buggyMemfdCodePageAdmit :=
  h11_cert_mpc_nonvacuous

example : cvePeekRejectsExploit ConstellationCore.RealCodeCvePedagogy.cveAntiPeekOk h12Witness = true :=
  h12_cve_peek_clean_rejects

example : cvePeekRejectsExploit buggyCveAntiPeekAllowPeek h12Witness = false :=
  h12_cve_peek_buggy_accepts_exploit

example : ¬ (∀ a : ConstellationCore.RealCodeCvePedagogy.CveDrillAttempt,
    cvePeekRejectsExploit buggyCveAntiPeekAllowPeek a = true) :=
  h12_cve_peek_disproof

example : cvePeekRejectsExploit ConstellationCore.RealCodeCvePedagogy.cveAntiPeekOk ≠
    cvePeekRejectsExploit buggyCveAntiPeekAllowPeek :=
  h12_cve_peek_nonvacuous

/-! ## Lab 14: Proof-Carrying Execution Kernel Pillar 53 (24 Theorems) -/

example (parent child : Nat) :
    ConstellationCore.RealCodeCvePedagogy.andNotBits 8
      (ConstellationCore.ProofCarryingExecKernel.effectiveCapMask parent child) parent = 0 ∧
    ConstellationCore.RealCodeCvePedagogy.andNotBits 8
      (ConstellationCore.ProofCarryingExecKernel.effectiveCapMask parent child) child = 0 :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_cap_attenuation_non_amplifying_bridge parent child

example (s : ConstellationCore.ProofCarryingExecKernel.OsSandboxState)
    (h : ConstellationCore.ProofCarryingExecKernel.osSandboxAdmit s = true) :
    ConstellationCore.RealCodeCvePedagogy.andBits 4 s.seals
      ConstellationCore.ProofCarryingExecKernel.REQUIRED_SEALS =
      ConstellationCore.ProofCarryingExecKernel.REQUIRED_SEALS ∧
    ConstellationCore.RealCodeCvePedagogy.andNotBits 8 s.requestedCapMask
      (ConstellationCore.ProofCarryingExecKernel.effectiveCapMask s.parentCapMask s.childCapMask) = 0 ∧
    ConstellationCore.RealCodeCvePedagogy.andNotBits 8
      (ConstellationCore.ProofCarryingExecKernel.effectiveCapMask s.parentCapMask s.childCapMask)
      s.parentCapMask = 0 ∧
    ConstellationCore.RealCodeCvePedagogy.andNotBits 8
      (ConstellationCore.ProofCarryingExecKernel.effectiveCapMask s.parentCapMask s.childCapMask)
      s.childCapMask = 0 ∧
    s.noNewPrivs = true ∧
    s.seccompEnabled = true ∧
    s.deniedSyscallsBlocked = true ∧
    s.sealedWriteDenied = true :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_sandbox_admit_sound_bridge s h

example (s : ConstellationCore.ProofCarryingExecKernel.OsSandboxState)
    (h : ConstellationCore.RealCodeCvePedagogy.andBits 4 s.seals
      ConstellationCore.ProofCarryingExecKernel.REQUIRED_SEALS ≠
      ConstellationCore.ProofCarryingExecKernel.REQUIRED_SEALS) :
    ConstellationCore.ProofCarryingExecKernel.osSandboxAdmit s = false :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_sandbox_rejects_unsealed_bridge s h

example (s : ConstellationCore.ProofCarryingExecKernel.OsSandboxState)
    (h : 0 < ConstellationCore.RealCodeCvePedagogy.andNotBits 8 s.requestedCapMask
      (ConstellationCore.ProofCarryingExecKernel.effectiveCapMask s.parentCapMask s.childCapMask)) :
    ConstellationCore.ProofCarryingExecKernel.osSandboxAdmit s = false :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_sandbox_rejects_cap_escalation_bridge s h

example (s : ConstellationCore.ProofCarryingExecKernel.OsSandboxState)
    (h : s.seccompEnabled = false) :
    ConstellationCore.ProofCarryingExecKernel.osSandboxAdmit s = false :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_sandbox_rejects_no_seccomp_bridge s h

example {t1 t2 m1 m2 : List Nat} (hlen : t1.length = t2.length) (hne : t1 ≠ t2) :
    ConstellationCore.ProofCarryingExecKernel.domainSeparatedPayload t1 m1 ≠
    ConstellationCore.ProofCarryingExecKernel.domainSeparatedPayload t2 m2 :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_crypto_domain_preimage_disjoint_bridge hlen hne

example (c : ConstellationCore.ProofCarryingExecKernel.CryptoReceiptState)
    (h : ConstellationCore.ProofCarryingExecKernel.cryptoReceiptAdmit c = true) :
    c.sigLen = 64 ∧
    c.pubKeyLen = 32 ∧
    c.domainTagOk = true ∧
    c.sCanonical = true ∧
    c.pointOnCurve = true ∧
    c.cofactorClear = true ∧
    c.ed25519Verified = true ∧
    c.digestMatches = true :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_crypto_receipt_admit_sound_bridge c h

example (c : ConstellationCore.ProofCarryingExecKernel.CryptoReceiptState)
    (h : c.sCanonical = false) :
    ConstellationCore.ProofCarryingExecKernel.cryptoReceiptAdmit c = false :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_crypto_receipt_rejects_malleable_s_bridge c h

example (c : ConstellationCore.ProofCarryingExecKernel.CryptoReceiptState)
    (h : c.domainTagOk = false) :
    ConstellationCore.ProofCarryingExecKernel.cryptoReceiptAdmit c = false :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_crypto_receipt_rejects_wrong_domain_bridge c h

example (n f q1 q2 overlap : Nat)
    (hn : n = 3 * f + 1) (hq1 : 2 * f + 1 ≤ q1) (hq2 : 2 * f + 1 ≤ q2)
    (hinc : q1 + q2 ≤ n + overlap) :
    f + 1 ≤ overlap :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_quorum_honest_overlap_bridge n f q1 q2 overlap hn hq1 hq2 hinc

example (n f q1 q2 overlap : Nat)
    (hn : 3 * f + 1 ≤ n) (hq1 : n - f ≤ q1) (hq2 : n - f ≤ q2)
    (hinc : q1 + q2 ≤ n + overlap) :
    f + 1 ≤ overlap :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_quorum_honest_overlap_general_bridge n f q1 q2 overlap hn hq1 hq2 hinc

example (t : ConstellationCore.ProofCarryingExecKernel.TLogQuorumState)
    (payload leftHash rightHash : List Nat)
    (h : ConstellationCore.ProofCarryingExecKernel.tlogQuorumAdmit t = true) :
    t.oldTreeSize ≤ t.newTreeSize ∧
    0 < t.newTreeSize ∧
    t.leafIndex < t.newTreeSize ∧
    3 * t.maxByzantine + 1 ≤ t.totalWitnesses ∧
    2 * t.maxByzantine + 1 ≤ t.signedDistinctWitnesses ∧
    t.signedDistinctWitnesses ≤ t.totalWitnesses ∧
    t.duplicateWitnessCount = 0 ∧
    t.consistencyProofValid = true ∧
    t.inclusionProofValid = true ∧
    t.merkleLeafTag = ConstellationCore.UniversalSixPillarBridge.merkleLeafPrefix ∧
    t.merkleInnerTag = ConstellationCore.UniversalSixPillarBridge.merkleInnerPrefix ∧
    ConstellationCore.UniversalSixPillarBridge.merkleLeafPreimage payload ≠
      ConstellationCore.UniversalSixPillarBridge.merkleInnerPreimage leftHash rightHash ∧
    t.allSigsValid = true :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_quorum_admit_sound_bridge t payload leftHash rightHash h

example (t : ConstellationCore.ProofCarryingExecKernel.TLogQuorumState)
    (h : 0 < t.duplicateWitnessCount) :
    ConstellationCore.ProofCarryingExecKernel.tlogQuorumAdmit t = false :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_rejects_duplicate_witness_bridge t h

example (t : ConstellationCore.ProofCarryingExecKernel.TLogQuorumState)
    (h : t.newTreeSize < t.oldTreeSize) :
    ConstellationCore.ProofCarryingExecKernel.tlogQuorumAdmit t = false :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_rejects_stale_rollback_bridge t h

example (s r1 r2 g : Nat)
    (hs : s ≤ ConstellationCore.ProofCarryingExecKernel.fsrsMaxStabilityBps)
    (h12 : r1 ≤ r2) (h2 : r2 ≤ 10000) :
    s ≤ ConstellationCore.ProofCarryingExecKernel.fsrsNextStabilityBps s r1 g ∧
    ConstellationCore.ProofCarryingExecKernel.fsrsNextStabilityBps s r1 g ≤
      ConstellationCore.ProofCarryingExecKernel.fsrsMaxStabilityBps ∧
    ConstellationCore.ProofCarryingExecKernel.fsrsNextStabilityBps s r2 g ≤
      ConstellationCore.ProofCarryingExecKernel.fsrsNextStabilityBps s r1 g :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_fsrs_next_stability_mono_and_capped_bridge s r1 r2 g hs h12 h2

example (stabBps retainBps : Nat)
    (hmin : ConstellationCore.ProofCarryingExecKernel.fsrsMinStabilityBps ≤ stabBps)
    (hret : retainBps ≤ 10000) :
    ConstellationCore.ProofCarryingExecKernel.fsrsMinStabilityBps ≤
      ConstellationCore.ProofCarryingExecKernel.fsrsLapseStabilityBps stabBps retainBps ∧
    ConstellationCore.ProofCarryingExecKernel.fsrsLapseStabilityBps stabBps retainBps ≤ stabBps :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_fsrs_lapse_bounds_bridge stabBps retainBps hmin hret

example (l : ConstellationCore.ProofCarryingExecKernel.LearningMasteryState)
    (h : ConstellationCore.ProofCarryingExecKernel.learningMasteryAdmit l = true) :
    ConstellationCore.RealCodeCvePedagogy.andNotBits 16 l.prereqMask l.masteredMask = 0 ∧
    0 < l.targetBit ∧
    ConstellationCore.RealCodeCvePedagogy.andBits 16 l.targetBit l.masteredMask = 0 ∧
    ConstellationCore.ProofCarryingExecKernel.fsrsMinStabilityBps ≤ l.stabBeforeBps ∧
    l.stabBeforeBps ≤ ConstellationCore.ProofCarryingExecKernel.fsrsMaxStabilityBps ∧
    l.retBps ≤ 10000 ∧
    l.recalled = true ∧
    l.stabAfterBps = ConstellationCore.ProofCarryingExecKernel.fsrsNextStabilityBps l.stabBeforeBps l.retBps l.gainBps ∧
    l.stabBeforeBps ≤ l.stabAfterBps ∧
    l.stabAfterBps ≤ ConstellationCore.ProofCarryingExecKernel.fsrsMaxStabilityBps :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_learning_mastery_admit_sound_bridge l h

example (l : ConstellationCore.ProofCarryingExecKernel.LearningMasteryState)
    (h : 0 < ConstellationCore.RealCodeCvePedagogy.andNotBits 16 l.prereqMask l.masteredMask) :
    ConstellationCore.ProofCarryingExecKernel.learningMasteryAdmit l = false :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_learning_rejects_missing_prereq_bridge l h

example (t : ConstellationCore.ProofCarryingExecKernel.TeachingGateState)
    (h : ConstellationCore.ProofCarryingExecKernel.teachingGateAdmit t = true) :
    t.counterexampleTriggered = true ∧
    0 < t.counterexampleWitnessHash ∧
    t.counterexampleRound < t.proofCreditRound ∧
    t.solutionLeaked = false ∧
    t.hintTier ≤ t.maxHintTier ∧
    t.zpdMinBps ≤ t.learnerRateBps ∧
    t.learnerRateBps ≤ t.zpdMaxBps ∧
    t.zpdMaxBps ≤ 10000 :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_teaching_gate_admit_sound_bridge t h

example (t : ConstellationCore.ProofCarryingExecKernel.TeachingGateState) :
    (t.counterexampleTriggered = false →
      ConstellationCore.ProofCarryingExecKernel.teachingGateAdmit t = false ∧
      ConstellationCore.ProofCarryingExecKernel.pcekTeachingCredit t = 0) ∧
    (t.proofCreditRound ≤ t.counterexampleRound →
      ConstellationCore.ProofCarryingExecKernel.teachingGateAdmit t = false ∧
      ConstellationCore.ProofCarryingExecKernel.pcekTeachingCredit t = 0) ∧
    (t.solutionLeaked = true →
      ConstellationCore.ProofCarryingExecKernel.teachingGateAdmit t = false ∧
      ConstellationCore.ProofCarryingExecKernel.pcekTeachingCredit t = 0) ∧
    ConstellationCore.ProofCarryingExecKernel.pcekTeachingCredit t ≤ t.maxCredit :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_teaching_counterexample_before_proof_unlock_bridge t

example (o : ConstellationCore.ProofCarryingExecKernel.OssPalomar7State)
    (h : ConstellationCore.ProofCarryingExecKernel.ossPalomar7Admit o = true) :
    o.k1To5Passed = 5 ∧
    o.k6SmuggledCount = 0 ∧
    o.k7InitHits = 0 ∧
    o.k7TrustCriticalViolations = 0 ∧
    o.dualTcbBps ≤ 500 ∧
    0 < o.mutantsTotal ∧
    o.mutantsCaught = o.mutantsTotal ∧
    o.externalDeps = 0 :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_oss_palomar7_admit_sound_bridge o h

example (b : ConstellationCore.ProofCarryingExecKernel.PcekBundle)
    (payload leftHash rightHash : List Nat)
    (proofOk bugCaught : Bool) (retBps minRetBps : Nat)
    (hPcek : ConstellationCore.ProofCarryingExecKernel.pcekBundleAdmit b = true)
    (hMast : awardMastery proofOk bugCaught retBps minRetBps = true) :
    MasteryGateSpec proofOk bugCaught retBps minRetBps ∧
    (ConstellationCore.RealCodeCvePedagogy.andBits 4 b.os.seals
        ConstellationCore.ProofCarryingExecKernel.REQUIRED_SEALS =
        ConstellationCore.ProofCarryingExecKernel.REQUIRED_SEALS ∧
     ConstellationCore.RealCodeCvePedagogy.andNotBits 8 b.os.requestedCapMask
        (ConstellationCore.ProofCarryingExecKernel.effectiveCapMask b.os.parentCapMask b.os.childCapMask) = 0 ∧
     b.os.noNewPrivs = true ∧ b.os.seccompEnabled = true) ∧
    (b.crypto.sigLen = 64 ∧ b.crypto.pubKeyLen = 32 ∧
     b.crypto.domainTagOk = true ∧ b.crypto.sCanonical = true ∧
     b.crypto.ed25519Verified = true ∧ b.crypto.digestMatches = true) ∧
    (b.tlog.oldTreeSize ≤ b.tlog.newTreeSize ∧
     3 * b.tlog.maxByzantine + 1 ≤ b.tlog.totalWitnesses ∧
     2 * b.tlog.maxByzantine + 1 ≤ b.tlog.signedDistinctWitnesses ∧
     b.tlog.duplicateWitnessCount = 0 ∧
     ConstellationCore.UniversalSixPillarBridge.merkleLeafPreimage payload ≠
       ConstellationCore.UniversalSixPillarBridge.merkleInnerPreimage leftHash rightHash) ∧
    (ConstellationCore.RealCodeCvePedagogy.andNotBits 16 b.learning.prereqMask b.learning.masteredMask = 0 ∧
     b.learning.recalled = true ∧
     b.learning.stabBeforeBps ≤ b.learning.stabAfterBps ∧
     b.learning.stabAfterBps ≤ ConstellationCore.ProofCarryingExecKernel.fsrsMaxStabilityBps) ∧
    (b.teaching.counterexampleTriggered = true ∧
     b.teaching.counterexampleRound < b.teaching.proofCreditRound ∧
     b.teaching.solutionLeaked = false ∧
     ConstellationCore.ProofCarryingExecKernel.pcekTeachingCredit b.teaching ≤ b.teaching.maxCredit) ∧
    (b.oss.k1To5Passed = 5 ∧ b.oss.k6SmuggledCount = 0 ∧
     b.oss.k7InitHits = 0 ∧ b.oss.k7TrustCriticalViolations = 0 ∧
     b.oss.dualTcbBps ≤ 500 ∧ b.oss.mutantsCaught = b.oss.mutantsTotal ∧
     b.oss.externalDeps = 0) :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_bundle_pedagogy_mastery_coupled_sound_bridge
    b payload leftHash rightHash proofOk bugCaught retBps minRetBps hPcek hMast

example (b : ConstellationCore.ProofCarryingExecKernel.PcekBundle) (inp : QedLeafInputs)
    (h : ConstellationCore.ProofCarryingExecKernel.pcekTrustedReleaseAdmit b inp = true) :
    ConstellationCore.ProofCarryingExecKernel.pcekBundleAdmit b = true ∧
    1 ≤ inp.targetThms ∧
    inp.checkedThms = inp.targetThms ∧
    inp.missingThms = 0 ∧
    inp.axiomStubs = 0 ∧
    inp.incompleteCount = 0 ∧
    inp.forbiddenAxioms = 0 ∧
    inp.smuggledCount = 0 :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_trusted_release_admit_sound_bridge b inp h

example :
    ConstellationCore.ProofCarryingExecKernel.osSandboxAdmit
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.os = true ∧
    ConstellationCore.ProofCarryingExecKernel.cryptoReceiptAdmit
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.crypto = true ∧
    ConstellationCore.ProofCarryingExecKernel.tlogQuorumAdmit
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.tlog = true ∧
    ConstellationCore.ProofCarryingExecKernel.learningMasteryAdmit
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.learning = true ∧
    ConstellationCore.ProofCarryingExecKernel.teachingGateAdmit
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.teaching = true ∧
    ConstellationCore.ProofCarryingExecKernel.ossPalomar7Admit
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.oss = true ∧
    ConstellationCore.ProofCarryingExecKernel.pcekBundleAdmit
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle = true ∧
    ConstellationCore.ProofCarryingExecKernel.pcekTeachingCredit
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.teaching = 15 ∧
    ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.learning.stabAfterBps = 1849 ∧
    (ConstellationCore.ProofCarryingExecKernel.pcekDomainHash [97, 98, 99]).length = 8 ∧
    0 < (ConstellationCore.ProofCarryingExecKernel.pcekDomainHash [97, 98, 99]).length :=
  ProofDojo.Labs.ProofCarryingExecKernel.nonvac_lab14_pcek_bundle_bridge

example :
    ConstellationCore.ProofCarryingExecKernel.onEd25519Curve
      ConstellationCore.ProofCarryingExecKernel.ED25519_BX
      ConstellationCore.ProofCarryingExecKernel.ED25519_BY = true :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_ed25519_basepoint_on_curve_bridge

example :
    ConstellationCore.ProofCarryingExecKernel.onEd25519Curve 0 1 = true :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_ed25519_identity_on_curve_bridge

example (y s : Nat) (h : ConstellationCore.ProofCarryingExecKernel.ED25519_L ≤ s) :
    ConstellationCore.ProofCarryingExecKernel.ed25519StrictAdmit y s = false :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_ed25519_strict_admit_rejects_malleable_s_bridge y s h

example :
    let leaf0 : List Nat := [97, 98, 99]
    let leaf1 : List Nat := [100, 101, 102]
    let root := ConstellationCore.ProofCarryingExecKernel.merkleNodeHash
      (ConstellationCore.ProofCarryingExecKernel.merkleLeafHash leaf0)
      (ConstellationCore.ProofCarryingExecKernel.merkleLeafHash leaf1)
    ConstellationCore.ProofCarryingExecKernel.verifyMerkleInclusion leaf0
      [(false, ConstellationCore.ProofCarryingExecKernel.merkleLeafHash leaf1)] root = true ∧
    ConstellationCore.ProofCarryingExecKernel.verifyMerkleInclusion leaf1
      [(true, ConstellationCore.ProofCarryingExecKernel.merkleLeafHash leaf0)] root = true :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_rfc6962_merkle_inclusion_verified_bridge

example :
    let leaf0 : List Nat := [97, 98, 99]
    let leaf1 : List Nat := [100, 101, 102]
    let root := ConstellationCore.ProofCarryingExecKernel.merkleNodeHash
      (ConstellationCore.ProofCarryingExecKernel.merkleLeafHash leaf0)
      (ConstellationCore.ProofCarryingExecKernel.merkleLeafHash leaf1)
    ConstellationCore.ProofCarryingExecKernel.verifyMerkleInclusion [97, 98, 100]
      [(false, ConstellationCore.ProofCarryingExecKernel.merkleLeafHash leaf1)] root = false :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_rfc6962_merkle_tamper_rejected_bridge

example (prog : List ConstellationCore.ProofCarryingExecKernel.PcekOp) (fuel val steps : Nat)
    (h : ConstellationCore.ProofCarryingExecKernel.pcekVmExec prog fuel = .ok val steps) :
    steps ≤ fuel ∧ val < 2^64 :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_vm_terminates_within_fuel_bridge prog fuel val steps h

example :
    ConstellationCore.ProofCarryingExecKernel.pcekVmExec
      [.push 7, .push 6, .mul, .push 11, .add, .dup, .xor, .push 42, .add, .halt] 32 =
      .ok 42 10 :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_vm_canonical_prog1_bridge

example :
    ConstellationCore.ProofCarryingExecKernel.pcekVmExec
      [.push 100, .push 37, .sub, .push 3, .mul, .push 5, .xor, .halt] 32 =
      .ok 184 8 :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_vm_canonical_prog2_bridge

example (prog : List ConstellationCore.ProofCarryingExecKernel.PcekOp) :
    ConstellationCore.ProofCarryingExecKernel.pcekVmExec prog 0 = .outOfFuel :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_vm_zero_fuel_out_of_fuel_bridge prog

example (s : ConstellationCore.ProofCarryingExecKernel.OsTripleJailState)
    (h : ConstellationCore.ProofCarryingExecKernel.osTripleJailAdmit s = true) :
    ConstellationCore.RealCodeCvePedagogy.andBits 4 s.base.seals
      ConstellationCore.ProofCarryingExecKernel.REQUIRED_SEALS =
      ConstellationCore.ProofCarryingExecKernel.REQUIRED_SEALS ∧
    ConstellationCore.RealCodeCvePedagogy.andNotBits 8 s.base.requestedCapMask
      (ConstellationCore.ProofCarryingExecKernel.effectiveCapMask s.base.parentCapMask s.base.childCapMask) = 0 ∧
    ConstellationCore.RealCodeCvePedagogy.andNotBits 8
      (ConstellationCore.ProofCarryingExecKernel.effectiveCapMask s.base.parentCapMask s.base.childCapMask)
      s.base.parentCapMask = 0 ∧
    ConstellationCore.RealCodeCvePedagogy.andNotBits 8
      (ConstellationCore.ProofCarryingExecKernel.effectiveCapMask s.base.parentCapMask s.base.childCapMask)
      s.base.childCapMask = 0 ∧
    s.base.noNewPrivs = true ∧
    s.base.seccompEnabled = true ∧
    s.base.deniedSyscallsBlocked = true ∧
    s.base.sealedWriteDenied = true ∧
    s.landlockFsRestricted = true ∧
    s.sealedCodeMmapReadOnly = true :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_triple_jail_sound_bridge s h

example (o : ConstellationCore.ProofCarryingExecKernel.OssPalomar8State)
    (h : ConstellationCore.ProofCarryingExecKernel.ossPalomar8Admit o = true) :
    o.base.k1To5Passed = 5 ∧
    o.base.k6SmuggledCount = 0 ∧
    o.base.k7InitHits = 0 ∧
    o.base.k7TrustCriticalViolations = 0 ∧
    o.base.dualTcbBps ≤ 500 ∧
    0 < o.base.mutantsTotal ∧
    o.base.mutantsCaught = o.base.mutantsTotal ∧
    o.base.externalDeps = 0 ∧
    o.k8RefutoVacuityCount = 0 :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_oss_palomar8_admit_sound_bridge o h

example (m : ConstellationCore.ProofCarryingExecKernel.PcekMasterState)
    (payload leftHash rightHash : List Nat)
    (h : ConstellationCore.ProofCarryingExecKernel.pcekMasterAdmit m = true) :
    (ConstellationCore.RealCodeCvePedagogy.andBits 4 m.os.base.seals
      ConstellationCore.ProofCarryingExecKernel.REQUIRED_SEALS =
      ConstellationCore.ProofCarryingExecKernel.REQUIRED_SEALS ∧
     ConstellationCore.RealCodeCvePedagogy.andNotBits 8 m.os.base.requestedCapMask
       (ConstellationCore.ProofCarryingExecKernel.effectiveCapMask m.os.base.parentCapMask m.os.base.childCapMask) = 0 ∧
     m.os.base.noNewPrivs = true ∧ m.os.base.seccompEnabled = true ∧
     m.os.landlockFsRestricted = true ∧ m.os.sealedCodeMmapReadOnly = true) ∧
    (m.crypto.sigLen = 64 ∧ m.crypto.pubKeyLen = 32 ∧
     m.crypto.domainTagOk = true ∧ m.crypto.sCanonical = true ∧
     m.crypto.ed25519Verified = true ∧ m.crypto.digestMatches = true ∧
     m.edY < ConstellationCore.ProofCarryingExecKernel.P25519 ∧
     m.edS < ConstellationCore.ProofCarryingExecKernel.ED25519_L ∧
     ConstellationCore.ProofCarryingExecKernel.onEd25519Curve m.curveX m.curveY = true) ∧
    (m.tlog.oldTreeSize ≤ m.tlog.newTreeSize ∧
     3 * m.tlog.maxByzantine + 1 ≤ m.tlog.totalWitnesses ∧
     2 * m.tlog.maxByzantine + 1 ≤ m.tlog.signedDistinctWitnesses ∧
     m.tlog.duplicateWitnessCount = 0 ∧
     ConstellationCore.UniversalSixPillarBridge.merkleLeafPreimage payload ≠
       ConstellationCore.UniversalSixPillarBridge.merkleInnerPreimage leftHash rightHash) ∧
    (ConstellationCore.RealCodeCvePedagogy.andNotBits 16 m.learning.prereqMask m.learning.masteredMask = 0 ∧
     m.learning.recalled = true ∧
     m.learning.stabBeforeBps ≤ m.learning.stabAfterBps ∧
     m.learning.stabAfterBps ≤ ConstellationCore.ProofCarryingExecKernel.fsrsMaxStabilityBps) ∧
    (m.teaching.counterexampleTriggered = true ∧
     m.teaching.counterexampleRound < m.teaching.proofCreditRound ∧
     m.teaching.solutionLeaked = false ∧
     ConstellationCore.ProofCarryingExecKernel.pcekTeachingCredit m.teaching ≤ m.teaching.maxCredit) ∧
    (m.oss.base.k1To5Passed = 5 ∧ m.oss.base.k6SmuggledCount = 0 ∧
     m.oss.base.k7InitHits = 0 ∧ m.oss.base.k7TrustCriticalViolations = 0 ∧
     m.oss.base.dualTcbBps ≤ 500 ∧ m.oss.base.mutantsCaught = m.oss.base.mutantsTotal ∧
     m.oss.base.externalDeps = 0 ∧ m.oss.k8RefutoVacuityCount = 0) ∧
    (∃ steps, ConstellationCore.ProofCarryingExecKernel.pcekVmExec m.vmProg m.vmFuel = .ok m.vmExpectedVal steps ∧
     steps ≤ m.vmFuel ∧ m.vmExpectedVal < 2^64) :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_six_pillar_master_sound_bridge m payload leftHash rightHash h

example :
    ConstellationCore.ProofCarryingExecKernel.pcekMasterAdmit
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekMaster = true ∧
    ConstellationCore.ProofCarryingExecKernel.osTripleJailAdmit
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekMaster.os = true ∧
    ConstellationCore.ProofCarryingExecKernel.ed25519StrictAdmit
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekMaster.edY
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekMaster.edS = true ∧
    ConstellationCore.ProofCarryingExecKernel.onEd25519Curve
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekMaster.curveX
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekMaster.curveY = true ∧
    ConstellationCore.ProofCarryingExecKernel.ossPalomar8Admit
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekMaster.oss = true ∧
    ConstellationCore.ProofCarryingExecKernel.pcekVmExec
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekMaster.vmProg
      ConstellationCore.ProofCarryingExecKernel.canonicalPcekMaster.vmFuel = .ok 42 10 :=
  ProofDojo.Labs.ProofCarryingExecKernel.pcek_nonvacuous_canonical_bridge

/-! ## BugInjection H13 Disproofs & 6 Non-Separability Ablations (10 Theorems) -/

example : pcekRejectsExploit ConstellationCore.ProofCarryingExecKernel.pcekBundleAdmit h13Witness = true :=
  h13_pcek_clean_rejects

example : pcekRejectsExploit buggyPcekBundleDropOsSeal h13Witness = false :=
  h13_pcek_buggy_accepts_exploit

example : ¬ (∀ b : ConstellationCore.ProofCarryingExecKernel.PcekBundle,
    pcekRejectsExploit buggyPcekBundleDropOsSeal b = true) :=
  h13_pcek_disproof

example : pcekRejectsExploit ConstellationCore.ProofCarryingExecKernel.pcekBundleAdmit ≠
    pcekRejectsExploit buggyPcekBundleDropOsSeal :=
  h13_pcek_nonvacuous

example :
    let b := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      os := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.os with seals := 7 } }
    ConstellationCore.ProofCarryingExecKernel.pcekBundleAdmit b = false ∧
    ConstellationCore.ProofCarryingExecKernel.osSandboxAdmit b.os = false ∧
    ConstellationCore.ProofCarryingExecKernel.cryptoReceiptAdmit b.crypto = true ∧
    ConstellationCore.ProofCarryingExecKernel.tlogQuorumAdmit b.tlog = true ∧
    ConstellationCore.ProofCarryingExecKernel.learningMasteryAdmit b.learning = true ∧
    ConstellationCore.ProofCarryingExecKernel.teachingGateAdmit b.teaching = true ∧
    ConstellationCore.ProofCarryingExecKernel.ossPalomar7Admit b.oss = true :=
  h13_pcek_ablation_1_os_unsealed

example :
    let b := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      crypto := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.crypto with sCanonical := false } }
    ConstellationCore.ProofCarryingExecKernel.pcekBundleAdmit b = false ∧
    ConstellationCore.ProofCarryingExecKernel.osSandboxAdmit b.os = true ∧
    ConstellationCore.ProofCarryingExecKernel.cryptoReceiptAdmit b.crypto = false ∧
    ConstellationCore.ProofCarryingExecKernel.tlogQuorumAdmit b.tlog = true ∧
    ConstellationCore.ProofCarryingExecKernel.learningMasteryAdmit b.learning = true ∧
    ConstellationCore.ProofCarryingExecKernel.teachingGateAdmit b.teaching = true ∧
    ConstellationCore.ProofCarryingExecKernel.ossPalomar7Admit b.oss = true :=
  h13_pcek_ablation_2_crypto_malleable

example :
    let b := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      tlog := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.tlog with duplicateWitnessCount := 1 } }
    ConstellationCore.ProofCarryingExecKernel.pcekBundleAdmit b = false ∧
    ConstellationCore.ProofCarryingExecKernel.osSandboxAdmit b.os = true ∧
    ConstellationCore.ProofCarryingExecKernel.cryptoReceiptAdmit b.crypto = true ∧
    ConstellationCore.ProofCarryingExecKernel.tlogQuorumAdmit b.tlog = false ∧
    ConstellationCore.ProofCarryingExecKernel.learningMasteryAdmit b.learning = true ∧
    ConstellationCore.ProofCarryingExecKernel.teachingGateAdmit b.teaching = true ∧
    ConstellationCore.ProofCarryingExecKernel.ossPalomar7Admit b.oss = true :=
  h13_pcek_ablation_3_decent_dup_witness

example :
    let b := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      learning := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.learning with masteredMask := 3 } }
    ConstellationCore.ProofCarryingExecKernel.pcekBundleAdmit b = false ∧
    ConstellationCore.ProofCarryingExecKernel.osSandboxAdmit b.os = true ∧
    ConstellationCore.ProofCarryingExecKernel.cryptoReceiptAdmit b.crypto = true ∧
    ConstellationCore.ProofCarryingExecKernel.tlogQuorumAdmit b.tlog = true ∧
    ConstellationCore.ProofCarryingExecKernel.learningMasteryAdmit b.learning = false ∧
    ConstellationCore.ProofCarryingExecKernel.teachingGateAdmit b.teaching = true ∧
    ConstellationCore.ProofCarryingExecKernel.ossPalomar7Admit b.oss = true :=
  h13_pcek_ablation_4_learning_missing_prereq

example :
    let b := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      teaching := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.teaching with counterexampleTriggered := false } }
    ConstellationCore.ProofCarryingExecKernel.pcekBundleAdmit b = false ∧
    ConstellationCore.ProofCarryingExecKernel.osSandboxAdmit b.os = true ∧
    ConstellationCore.ProofCarryingExecKernel.cryptoReceiptAdmit b.crypto = true ∧
    ConstellationCore.ProofCarryingExecKernel.tlogQuorumAdmit b.tlog = true ∧
    ConstellationCore.ProofCarryingExecKernel.learningMasteryAdmit b.learning = true ∧
    ConstellationCore.ProofCarryingExecKernel.teachingGateAdmit b.teaching = false ∧
    ConstellationCore.ProofCarryingExecKernel.pcekTeachingCredit b.teaching = 0 ∧
    ConstellationCore.ProofCarryingExecKernel.ossPalomar7Admit b.oss = true :=
  h13_pcek_ablation_5_teaching_skip_counterexample

example :
    let b := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      oss := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.oss with k6SmuggledCount := 1 } }
    ConstellationCore.ProofCarryingExecKernel.pcekBundleAdmit b = false ∧
    ConstellationCore.ProofCarryingExecKernel.osSandboxAdmit b.os = true ∧
    ConstellationCore.ProofCarryingExecKernel.cryptoReceiptAdmit b.crypto = true ∧
    ConstellationCore.ProofCarryingExecKernel.tlogQuorumAdmit b.tlog = true ∧
    ConstellationCore.ProofCarryingExecKernel.learningMasteryAdmit b.learning = true ∧
    ConstellationCore.ProofCarryingExecKernel.teachingGateAdmit b.teaching = true ∧
    ConstellationCore.ProofCarryingExecKernel.ossPalomar7Admit b.oss = false :=
  h13_pcek_ablation_6_oss_k6_smuggle

/-! ## Lab 15: NIST FIPS 203 ML-KEM + Proof-Carrying Attestation Pillar 54 (20 Theorems) -/

example (w : ConstellationCore.ProofCarryingPqcAttest.PqcCompressWidth) (x : Nat)
    (hx : x < ConstellationCore.ProofCarryingPqcAttest.PQC_MLKEM_Q) :
    ConstellationCore.ProofCarryingPqcAttest.pqcCompressBarrettCT w x =
      ConstellationCore.ProofCarryingPqcAttest.pqcCompressExact w x :=
  ProofDojo.Labs.PqcProofAttest.pqc_barrett_compress_exact_all_d_bridge w x hx

example (w : ConstellationCore.ProofCarryingPqcAttest.PqcCompressWidth) (x : Nat)
    (hx : x < ConstellationCore.ProofCarryingPqcAttest.PQC_MLKEM_Q) :
    ConstellationCore.ProofCarryingPqcAttest.pqcCircDistModQ x
      (ConstellationCore.ProofCarryingPqcAttest.pqcDecompress w
        (ConstellationCore.ProofCarryingPqcAttest.pqcCompressBarrettCT w x)) ≤
      ConstellationCore.ProofCarryingPqcAttest.pqcDistortionCap w :=
  ProofDojo.Labs.PqcProofAttest.pqc_decompress_compress_distortion_bound_bridge w x hx

example (eShift : Nat) (he : eShift ≤ 1663) :
    ConstellationCore.ProofCarryingPqcAttest.pqcCompressExact .d1
      ((ConstellationCore.ProofCarryingPqcAttest.PQC_MLKEM_Q + eShift - 832) %
        ConstellationCore.ProofCarryingPqcAttest.PQC_MLKEM_Q) = 0 ∧
    ConstellationCore.ProofCarryingPqcAttest.pqcCompressExact .d1
      ((1665 + ConstellationCore.ProofCarryingPqcAttest.PQC_MLKEM_Q + eShift - 832) %
        ConstellationCore.ProofCarryingPqcAttest.PQC_MLKEM_Q) = 1 :=
  ProofDojo.Labs.PqcProofAttest.pqc_noise_margin_recovery_bridge eShift he

example :
    ConstellationCore.ProofCarryingPqcAttest.pqcCompressExact .d1
      ((1665 + 832) % ConstellationCore.ProofCarryingPqcAttest.PQC_MLKEM_Q) = 0 :=
  ProofDojo.Labs.PqcProofAttest.pqc_noise_margin_sharp_flip_bridge

example :
    ConstellationCore.ProofCarryingPqcAttest.pqcCompressExact .d10 2079 = 640 ∧
    (((2079 * 2 ^ 10 + 1664) * 1290167) / (2 ^ 32)) % (2 ^ 10) = 639 :=
  ProofDojo.Labs.PqcProofAttest.pqc_barrett_d10_bias_mutant_witness_bridge

example (cs : List Nat) :
    ConstellationCore.ProofCarryingPqcAttest.pqcEkAllCanonicalB cs = true ↔
      ConstellationCore.ProofCarryingPqcAttest.PqcEkAllCanonical cs :=
  ProofDojo.Labs.PqcProofAttest.pqc_ek_canonical_iff_lt_3329_bridge cs

example :
    ConstellationCore.ProofCarryingPqcAttest.pqcEkAllCanonicalB [0, 17, 1664, 3328] = true ∧
    ConstellationCore.ProofCarryingPqcAttest.pqcEkAllCanonicalB [3329, 0] = false ∧
    ConstellationCore.ProofCarryingPqcAttest.pqcEkAllCanonicalB [0, 4095] = false :=
  ProofDojo.Labs.PqcProofAttest.pqc_ek_rejects_noncanonical_witness_bridge

example (ct kBar kRej : List Nat) :
    ConstellationCore.ProofCarryingPqcAttest.pqcFoSelect ct ct kBar kRej = kBar :=
  ProofDojo.Labs.PqcProofAttest.pqc_fo_select_valid_returns_kbar_bridge ct kBar kRej

example (ct ctPrime kBar kRej : List Nat) (hne : ct ≠ ctPrime) :
    ConstellationCore.ProofCarryingPqcAttest.pqcFoSelect ct ctPrime kBar kRej = kRej :=
  ProofDojo.Labs.PqcProofAttest.pqc_fo_select_tampered_returns_implicit_reject_bridge ct ctPrime kBar kRej hne

example (leaf left right : List Nat) :
    ConstellationCore.ProofCarryingPqcAttest.pqcRfc6962LeafPreimage leaf ≠
      ConstellationCore.ProofCarryingPqcAttest.pqcRfc6962NodePreimage left right :=
  ProofDojo.Labs.PqcProofAttest.pqc_rfc6962_leaf_node_disjoint_bridge leaf left right

example (t1 t2 p1 p2 : List Nat) (hne : t1.length ≠ t2.length) :
    ConstellationCore.ProofCarryingPqcAttest.pqcDssePaePreimage t1 p1 ≠
      ConstellationCore.ProofCarryingPqcAttest.pqcDssePaePreimage t2 p2 :=
  ProofDojo.Labs.PqcProofAttest.pqc_dsse_pae_distinct_type_len_bridge t1 t2 p1 p2 hne

example (f n q1 q2 : Nat)
    (hn : 3 * f + 1 ≤ n) (hq1 : n ≤ q1 + f) (hq2 : n ≤ q2 + f) :
    n + (f + 1) ≤ q1 + q2 :=
  ProofDojo.Labs.PqcProofAttest.pqc_bft_distinct_witness_quorum_overlap_bridge f n q1 q2 hn hq1 hq2

example (s : ConstellationCore.ProofCarryingPqcAttest.PqcAttestAdmissionState)
    (h : ConstellationCore.ProofCarryingPqcAttest.pqcAttestAdmit s = true) :
    s.subjectsDigestOk = true ∧
    s.dsseEd25519Ok = true ∧
    s.rfc6962MerkleOk = true ∧
    3 * s.maxByzantine + 1 ≤ s.totalWitnesses ∧
    s.totalWitnesses ≤ s.validDistinctSigners + s.maxByzantine ∧
    s.duplicateSigners = 0 ∧
    s.palomar8Passed = true ∧
    s.k8RefutoVacuous = 0 ∧
    s.elfDivInstructions = 0 ∧
    1 ≤ s.landlockAbi ∧
    s.memfdSealedWriteEperm = true :=
  ProofDojo.Labs.PqcProofAttest.pqc_attest_admit_sound_bridge s h

example (s : ConstellationCore.ProofCarryingPqcAttest.PqcAttestAdmissionState)
    (hdiv : 0 < s.elfDivInstructions) :
    ConstellationCore.ProofCarryingPqcAttest.pqcAttestAdmit s = false :=
  ProofDojo.Labs.PqcProofAttest.pqc_attest_rejects_kyberslash_div_bridge s hdiv

example (s : ConstellationCore.ProofCarryingPqcAttest.PqcAttestAdmissionState)
    (hunder : s.validDistinctSigners + s.maxByzantine < s.totalWitnesses) :
    ConstellationCore.ProofCarryingPqcAttest.pqcAttestAdmit s = false :=
  ProofDojo.Labs.PqcProofAttest.pqc_attest_rejects_underquorum_bridge s hunder

example (s : ConstellationCore.ProofCarryingPqcAttest.PqcAttestAdmissionState)
    (hvac : 0 < s.k8RefutoVacuous) :
    ConstellationCore.ProofCarryingPqcAttest.pqcAttestAdmit s = false :=
  ProofDojo.Labs.PqcProofAttest.pqc_attest_rejects_k8_vacuity_bridge s hvac

example (m : Nat) (att : ConstellationCore.ProofCarryingPqcAttest.PqcSocraticAttempt)
    (hpeek : att.peekedBeforeCommit = true) :
    ConstellationCore.ProofCarryingPqcAttest.pqcSocraticCredit att = false ∧
    ConstellationCore.ProofCarryingPqcAttest.pqcSocraticMasteryStep m att = m :=
  ProofDojo.Labs.PqcProofAttest.pqc_socratic_peek_forfeits_credit_bridge m att hpeek

example (m : Nat) (att : ConstellationCore.ProofCarryingPqcAttest.PqcSocraticAttempt) :
    m ≤ ConstellationCore.ProofCarryingPqcAttest.pqcSocraticMasteryStep m att ∧
    ConstellationCore.ProofCarryingPqcAttest.pqcSocraticMasteryStep m att ≤ m + 1 :=
  ProofDojo.Labs.PqcProofAttest.pqc_socratic_anti_peek_monotone_bridge m att

example (b : ConstellationCore.ProofCarryingPqcAttest.PqcAttestMasterBundle)
    (leaf left right : List Nat)
    (proofOk bugCaught : Bool) (retBps minRetBps : Nat)
    (hPqc : ConstellationCore.ProofCarryingPqcAttest.pqcMasterBundleAdmit b = true)
    (hMast : ProofDojo.Pedagogy.awardMastery proofOk bugCaught retBps minRetBps = true) :
    ProofDojo.Spec.MasteryGateSpec proofOk bugCaught retBps minRetBps ∧
    (b.attest.elfDivInstructions = 0 ∧ b.attest.k8RefutoVacuous = 0 ∧ 1 ≤ b.attest.landlockAbi) ∧
    (b.attest.totalWitnesses + (b.attest.maxByzantine + 1) ≤
      b.attest.validDistinctSigners + b.attest.validDistinctSigners) ∧
    ConstellationCore.ProofCarryingPqcAttest.pqcRfc6962LeafPreimage leaf ≠
      ConstellationCore.ProofCarryingPqcAttest.pqcRfc6962NodePreimage left right ∧
    ConstellationCore.ProofCarryingPqcAttest.PqcEkAllCanonical b.ekCoeffs ∧
    ConstellationCore.ProofCarryingPqcAttest.pqcSocraticCredit b.socratic = true :=
  ProofDojo.Labs.PqcProofAttest.pqc_master_bundle_pedagogy_coupled_sound_bridge
    b leaf left right proofOk bugCaught retBps minRetBps hPqc hMast

example :
    ConstellationCore.ProofCarryingPqcAttest.pqcMasterBundleAdmit
      ConstellationCore.ProofCarryingPqcAttest.canonicalPqcMasterBundle = true ∧
    ConstellationCore.ProofCarryingPqcAttest.pqcAttestAdmit
      ConstellationCore.ProofCarryingPqcAttest.canonicalPqcAttestState = true :=
  ProofDojo.Labs.PqcProofAttest.pqc_master_nonvacuous_canonical_bridge

/-! ## BugInjection H14 (Lab 15 PQC Attestation): Disproofs & 4 Ablations (8 Theorems) -/

example :
    pqcAttestRejectsExploit ConstellationCore.ProofCarryingPqcAttest.pqcMasterBundleAdmit h14Witness = true :=
  h14_pqc_clean_rejects

example :
    pqcAttestRejectsExploit buggyPqcBundleDropZeroDiv h14Witness = false :=
  h14_pqc_buggy_accepts_exploit

example :
    ¬ (∀ b : ConstellationCore.ProofCarryingPqcAttest.PqcAttestMasterBundle,
        pqcAttestRejectsExploit buggyPqcBundleDropZeroDiv b = true) :=
  h14_pqc_disproof

example :
    pqcAttestRejectsExploit ConstellationCore.ProofCarryingPqcAttest.pqcMasterBundleAdmit ≠
    pqcAttestRejectsExploit buggyPqcBundleDropZeroDiv :=
  h14_pqc_nonvacuous

example :
    ConstellationCore.ProofCarryingPqcAttest.pqcMasterBundleAdmit
      { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcMasterBundle with
        attest := { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcAttestState with
          elfDivInstructions := 1 } } = false :=
  h14_pqc_ablation_1_kyberslash_div

example :
    ConstellationCore.ProofCarryingPqcAttest.pqcMasterBundleAdmit
      { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcMasterBundle with
        ekCoeffs := [0, 3329] } = false :=
  h14_pqc_ablation_2_noncanon_ek

example :
    ConstellationCore.ProofCarryingPqcAttest.pqcMasterBundleAdmit
      { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcMasterBundle with
        attest := { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcAttestState with
          validDistinctSigners := 2 } } = false :=
  h14_pqc_ablation_3_bft_underquorum

example :
    ConstellationCore.ProofCarryingPqcAttest.pqcMasterBundleAdmit
      { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcMasterBundle with
        socratic := { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcMasterBundle.socratic with
          peekedBeforeCommit := true } } = false :=
  h14_pqc_ablation_4_socratic_peek

/-! ## Strict Standard Axiom Pinning (301 Audited Theorems, strictly `<= {propext}`) -/

-- Pedagogy & ZPD (8 theorems)

/-- info: 'ProofDojo.Pedagogy.awardMastery_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Pedagogy.awardMastery_sound

/-- info: 'ProofDojo.Pedagogy.awardMastery_complete' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Pedagogy.awardMastery_complete

/-- info: 'ProofDojo.Pedagogy.inZpdFrontier_unmastered' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Pedagogy.inZpdFrontier_unmastered

/-- info: 'ProofDojo.Pedagogy.listAll_mem_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Pedagogy.listAll_mem_true

/-- info: 'ProofDojo.Pedagogy.inZpdFrontier_prereqs_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Pedagogy.inZpdFrontier_prereqs_ok

/-- info: 'ProofDojo.Pedagogy.dagRank_no_two_cycle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Pedagogy.dagRank_no_two_cycle

/-- info: 'ProofDojo.Pedagogy.dagRank_no_three_cycle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Pedagogy.dagRank_no_three_cycle

/-- info: 'ProofDojo.Pedagogy.awardMastery_floor_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Pedagogy.awardMastery_floor_monotone

-- Lab 1: OS Landlock LSM (6 theorems)

/-- info: 'ProofDojo.Labs.OsLandlock.maskSubset_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsLandlock.maskSubset_sound

/-- info: 'ProofDojo.Labs.OsLandlock.restrictSelf_no_escalation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsLandlock.restrictSelf_no_escalation

/-- info: 'ProofDojo.Labs.OsLandlock.applyRules_no_escalation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsLandlock.applyRules_no_escalation

/-- info: 'ProofDojo.Labs.OsLandlock.abiMaskSanitize_bounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsLandlock.abiMaskSanitize_bounded

/-- info: 'ProofDojo.Labs.OsLandlock.renameAllowed_no_escalation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsLandlock.renameAllowed_no_escalation

/-- info: 'ProofDojo.Labs.OsLandlock.landlockTransitionSafe_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsLandlock.landlockTransitionSafe_sound

-- Lab 2: Crypto FROST (4 theorems)

/-- info: 'ProofDojo.Labs.CryptoFrost.consumeNonce_requires_fresh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CryptoFrost.consumeNonce_requires_fresh

/-- info: 'ProofDojo.Labs.CryptoFrost.findInvalidSigner_none_all_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CryptoFrost.findInvalidSigner_none_all_valid

/-- info: 'ProofDojo.Labs.CryptoFrost.findInvalidSigner_some_is_invalid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CryptoFrost.findInvalidSigner_some_is_invalid

/-- info: 'ProofDojo.Labs.CryptoFrost.frostAggregateSafe_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CryptoFrost.frostAggregateSafe_sound

-- Lab 3: Decentralized MLS TreeKEM (3 theorems)

/-- info: 'ProofDojo.Labs.DecentMls.ratchetTreeNodes_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentMls.ratchetTreeNodes_pos

/-- info: 'ProofDojo.Labs.DecentMls.mlsCommitSafe_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentMls.mlsCommitSafe_sound

/-- info: 'ProofDojo.Labs.DecentMls.mlsCommitSafe_epoch_strict_gt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentMls.mlsCommitSafe_epoch_strict_gt

-- Lab 4: OS eBPF ALU32 (9 theorems)

/-- info: 'ProofDojo.Labs.OsEbpfAlu32.u32ToS32_nonneg_of_lt_signBit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsEbpfAlu32.u32ToS32_nonneg_of_lt_signBit

/-- info: 'ProofDojo.Labs.OsEbpfAlu32.u32ToS32_neg_of_ge_signBit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsEbpfAlu32.u32ToS32_neg_of_ge_signBit

/-- info: 'ProofDojo.Labs.OsEbpfAlu32.lt_signBit_of_u32ToS32_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsEbpfAlu32.lt_signBit_of_u32ToS32_nonneg

/-- info: 'ProofDojo.Labs.OsEbpfAlu32.refineSignedNonNeg_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsEbpfAlu32.refineSignedNonNeg_sound

/-- info: 'ProofDojo.Labs.OsEbpfAlu32.alu32AddWrap_no_wrap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsEbpfAlu32.alu32AddWrap_no_wrap

/-- info: 'ProofDojo.Labs.OsEbpfAlu32.ebpfAlu32AccessSafe_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsEbpfAlu32.ebpfAlu32AccessSafe_sound

/-- info: 'ProofDojo.Labs.OsEbpfAlu32.ebpfAlu32AccessSafe_concrete_in_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsEbpfAlu32.ebpfAlu32AccessSafe_concrete_in_bounds

/-- info: 'ProofDojo.Labs.OsEbpfAlu32.ebpf_alu32_sign_confusion_counterexample' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsEbpfAlu32.ebpf_alu32_sign_confusion_counterexample

/-- info: 'ProofDojo.Labs.OsEbpfAlu32.ebpf_alu32_sign_confusion_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsEbpfAlu32.ebpf_alu32_sign_confusion_disproof

-- Lab 5: Decentralized BFT 3f+1 Quorum (11 theorems)

/-- info: 'ProofDojo.Labs.DecentBftQuorum.quorum_overlap_inclusion_exclusion' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentBftQuorum.quorum_overlap_inclusion_exclusion

/-- info: 'ProofDojo.Labs.DecentBftQuorum.overlap_le_byz_add_honest_overlap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentBftQuorum.overlap_le_byz_add_honest_overlap

/-- info: 'ProofDojo.Labs.DecentBftQuorum.countPred_pos_implies_exists' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentBftQuorum.countPred_pos_implies_exists

/-- info: 'ProofDojo.Labs.DecentBftQuorum.bft_honest_overlap_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentBftQuorum.bft_honest_overlap_pos

/-- info: 'ProofDojo.Labs.DecentBftQuorum.bft_exists_honest_intersection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentBftQuorum.bft_exists_honest_intersection

/-- info: 'ProofDojo.Labs.DecentBftQuorum.bft_no_equivocation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentBftQuorum.bft_no_equivocation

/-- info: 'ProofDojo.Labs.DecentBftQuorum.bft_classic_quorum_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentBftQuorum.bft_classic_quorum_safe

/-- info: 'ProofDojo.Labs.DecentBftQuorum.bftQuorumSafe_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentBftQuorum.bftQuorumSafe_sound

/-- info: 'ProofDojo.Labs.DecentBftQuorum.bft_subquorum_2f_splitbrain_minimal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentBftQuorum.bft_subquorum_2f_splitbrain_minimal

/-- info: 'ProofDojo.Labs.DecentBftQuorum.bft_subquorum_2f_splitbrain_parametric' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentBftQuorum.bft_subquorum_2f_splitbrain_parametric

/-- info: 'ProofDojo.Labs.DecentBftQuorum.bft_subquorum_buggy_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentBftQuorum.bft_subquorum_buggy_disproof

-- Lab 7 (VeriEpoch OS): Confidential Realm + WASI Attenuation (10 theorems)

/-- info: 'ProofDojo.Labs.OsRealmWasi.andBits_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsRealmWasi.andBits_comm

/-- info: 'ProofDojo.Labs.OsRealmWasi.andBits_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsRealmWasi.andBits_assoc

/-- info: 'ProofDojo.Labs.OsRealmWasi.andBits_absorb_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsRealmWasi.andBits_absorb_left

/-- info: 'ProofDojo.Labs.OsRealmWasi.andNotBits_of_andBits_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsRealmWasi.andNotBits_of_andBits_zero

/-- info: 'ProofDojo.Labs.OsRealmWasi.wasiCapAttenuate_subset_parent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsRealmWasi.wasiCapAttenuate_subset_parent

/-- info: 'ProofDojo.Labs.OsRealmWasi.wasiCapAttenuate_transitive_subset' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsRealmWasi.wasiCapAttenuate_transitive_subset

/-- info: 'ProofDojo.Labs.OsRealmWasi.realmWasi_admit_implies_isolation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsRealmWasi.realmWasi_admit_implies_isolation

/-- info: 'ProofDojo.Labs.OsRealmWasi.realmWasi_rejects_debug_enabled' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsRealmWasi.realmWasi_rejects_debug_enabled

/-- info: 'ProofDojo.Labs.OsRealmWasi.realmWasi_rejects_host_alias' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsRealmWasi.realmWasi_rejects_host_alias

/-- info: 'ProofDojo.Labs.OsRealmWasi.realmWasi_rejects_ambient_fd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.OsRealmWasi.realmWasi_rejects_ambient_fd

-- Lab 8 (VeriEpoch Crypto/Decentralized): C2SP Witness Quorum + EIP-7594 PeerDAS (10 theorems)

/-- info: 'ProofDojo.Labs.DecentC2spPeerDas.pow2Nat_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentC2spPeerDas.pow2Nat_pos

/-- info: 'ProofDojo.Labs.DecentC2spPeerDas.pow2Nat_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentC2spPeerDas.pow2Nat_mono

/-- info: 'ProofDojo.Labs.DecentC2spPeerDas.c2sp_quorum_intersection_honest_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentC2spPeerDas.c2sp_quorum_intersection_honest_witness

/-- info: 'ProofDojo.Labs.DecentC2spPeerDas.c2sp_admit_implies_anti_split_view_and_das' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentC2spPeerDas.c2sp_admit_implies_anti_split_view_and_das

/-- info: 'ProofDojo.Labs.DecentC2spPeerDas.c2sp_admit_quorum_overlap_honest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentC2spPeerDas.c2sp_admit_quorum_overlap_honest

/-- info: 'ProofDojo.Labs.DecentC2spPeerDas.peerdas_soundness_monotone_in_samples' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentC2spPeerDas.peerdas_soundness_monotone_in_samples

/-- info: 'ProofDojo.Labs.DecentC2spPeerDas.peerdas_sixteen_samples_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentC2spPeerDas.peerdas_sixteen_samples_bound

/-- info: 'ProofDojo.Labs.DecentC2spPeerDas.c2sp_rejects_domain_prefix_collision' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentC2spPeerDas.c2sp_rejects_domain_prefix_collision

/-- info: 'ProofDojo.Labs.DecentC2spPeerDas.c2sp_rejects_underquorum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentC2spPeerDas.c2sp_rejects_underquorum

/-- info: 'ProofDojo.Labs.DecentC2spPeerDas.c2sp_rejects_tree_rollback' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentC2spPeerDas.c2sp_rejects_tree_rollback

-- Lab 9 (VeriEpoch Learning/Teaching): Anytime-Valid e-Process RLVR + Q-Matrix ZPD (11 theorems)

/-- info: 'ProofDojo.Labs.LearningRlvrZpd.rlvr_unkilled_mutant_forces_zero_wealth' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.LearningRlvrZpd.rlvr_unkilled_mutant_forces_zero_wealth

/-- info: 'ProofDojo.Labs.LearningRlvrZpd.rlvr_unclean_kernel6_forces_zero_wealth' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.LearningRlvrZpd.rlvr_unclean_kernel6_forces_zero_wealth

/-- info: 'ProofDojo.Labs.LearningRlvrZpd.rlvr_null_supermartingale_bounded_by_scale' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.LearningRlvrZpd.rlvr_null_supermartingale_bounded_by_scale

/-- info: 'ProofDojo.Labs.LearningRlvrZpd.rlvr_null_supermartingale_never_promotes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.LearningRlvrZpd.rlvr_null_supermartingale_never_promotes

/-- info: 'ProofDojo.Labs.LearningRlvrZpd.rlvr_admit_implies_verified_threshold' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.LearningRlvrZpd.rlvr_admit_implies_verified_threshold

/-- info: 'ProofDojo.Labs.LearningRlvrZpd.teaching_admit_implies_prereq_and_zpd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.LearningRlvrZpd.teaching_admit_implies_prereq_and_zpd

/-- info: 'ProofDojo.Labs.LearningRlvrZpd.teaching_diagnostic_blame_blocks_admit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.LearningRlvrZpd.teaching_diagnostic_blame_blocks_admit

/-- info: 'ProofDojo.Labs.LearningRlvrZpd.teaching_rejects_answer_leak' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.LearningRlvrZpd.teaching_rejects_answer_leak

/-- info: 'ProofDojo.Labs.LearningRlvrZpd.teaching_rasch_margin_monotone' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.LearningRlvrZpd.teaching_rasch_margin_monotone

/-- info: 'ProofDojo.Labs.LearningRlvrZpd.teaching_rejects_out_of_zpd_hard' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.LearningRlvrZpd.teaching_rejects_out_of_zpd_hard

/-- info: 'ProofDojo.Labs.LearningRlvrZpd.rlvrZpd_mastery_admit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.LearningRlvrZpd.rlvrZpd_mastery_admit_sound

-- BugInjection H1–H8 (32 theorems)

/-- info: 'ProofDojo.BugInjection.h1_landlock_clean_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h1_landlock_clean_safe

/-- info: 'ProofDojo.BugInjection.h1_landlock_buggy_escalates' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h1_landlock_buggy_escalates

/-- info: 'ProofDojo.BugInjection.h1_landlock_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h1_landlock_disproof

/-- info: 'ProofDojo.BugInjection.h1_landlock_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h1_landlock_nonvacuous

/-- info: 'ProofDojo.BugInjection.h2_frost_clean_rejects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h2_frost_clean_rejects

/-- info: 'ProofDojo.BugInjection.h2_frost_buggy_accepts_exploit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h2_frost_buggy_accepts_exploit

/-- info: 'ProofDojo.BugInjection.h2_frost_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h2_frost_disproof

/-- info: 'ProofDojo.BugInjection.h2_frost_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h2_frost_nonvacuous

/-- info: 'ProofDojo.BugInjection.h3_mls_clean_rejects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h3_mls_clean_rejects

/-- info: 'ProofDojo.BugInjection.h3_mls_buggy_accepts_exploit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h3_mls_buggy_accepts_exploit

/-- info: 'ProofDojo.BugInjection.h3_mls_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h3_mls_disproof

/-- info: 'ProofDojo.BugInjection.h3_mls_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h3_mls_nonvacuous

/-- info: 'ProofDojo.BugInjection.h4_ebpf_clean_rejects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h4_ebpf_clean_rejects

/-- info: 'ProofDojo.BugInjection.h4_ebpf_buggy_accepts_exploit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h4_ebpf_buggy_accepts_exploit

/-- info: 'ProofDojo.BugInjection.h4_ebpf_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h4_ebpf_disproof

/-- info: 'ProofDojo.BugInjection.h4_ebpf_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h4_ebpf_nonvacuous

/-- info: 'ProofDojo.BugInjection.h5_bft_clean_rejects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h5_bft_clean_rejects

/-- info: 'ProofDojo.BugInjection.h5_bft_buggy_accepts_exploit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h5_bft_buggy_accepts_exploit

/-- info: 'ProofDojo.BugInjection.h5_bft_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h5_bft_disproof

/-- info: 'ProofDojo.BugInjection.h5_bft_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h5_bft_nonvacuous

/-- info: 'ProofDojo.BugInjection.h6_realm_clean_rejects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h6_realm_clean_rejects

/-- info: 'ProofDojo.BugInjection.h6_realm_buggy_accepts_exploit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h6_realm_buggy_accepts_exploit

/-- info: 'ProofDojo.BugInjection.h6_realm_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h6_realm_disproof

/-- info: 'ProofDojo.BugInjection.h6_realm_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h6_realm_nonvacuous

/-- info: 'ProofDojo.BugInjection.h7_c2sp_clean_rejects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h7_c2sp_clean_rejects

/-- info: 'ProofDojo.BugInjection.h7_c2sp_buggy_accepts_exploit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h7_c2sp_buggy_accepts_exploit

/-- info: 'ProofDojo.BugInjection.h7_c2sp_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h7_c2sp_disproof

/-- info: 'ProofDojo.BugInjection.h7_c2sp_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h7_c2sp_nonvacuous

/-- info: 'ProofDojo.BugInjection.h8_rlvr_clean_rejects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h8_rlvr_clean_rejects

/-- info: 'ProofDojo.BugInjection.h8_rlvr_buggy_accepts_exploit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h8_rlvr_buggy_accepts_exploit

/-- info: 'ProofDojo.BugInjection.h8_rlvr_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h8_rlvr_disproof

/-- info: 'ProofDojo.BugInjection.h8_rlvr_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h8_rlvr_nonvacuous

-- Constructive Non-Vacuity Inhabitants (11 theorems)

/-- info: 'ProofDojo.NonVacuity.nonvac_pedagogy_mastery' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_pedagogy_mastery

/-- info: 'ProofDojo.NonVacuity.nonvac_pedagogy_zpd_ready' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_pedagogy_zpd_ready

/-- info: 'ProofDojo.NonVacuity.nonvac_os_landlock_transition' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_os_landlock_transition

/-- info: 'ProofDojo.NonVacuity.nonvac_crypto_frost_aggregate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_crypto_frost_aggregate

/-- info: 'ProofDojo.NonVacuity.nonvac_decent_mls_commit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_decent_mls_commit

/-- info: 'ProofDojo.NonVacuity.nonvac_os_ebpf_alu32_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_os_ebpf_alu32_safe

/-- info: 'ProofDojo.NonVacuity.nonvac_decent_bft_quorum_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_decent_bft_quorum_safe

/-- info: 'ProofDojo.NonVacuity.nonvac_os_realm_wasi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_os_realm_wasi

/-- info: 'ProofDojo.NonVacuity.nonvac_decent_c2sp_peerdas' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_decent_c2sp_peerdas

/-- info: 'ProofDojo.NonVacuity.nonvac_learning_rlvr_zpd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_learning_rlvr_zpd

/-- info: 'ProofDojo.NonVacuity.nonvac_veriworld_control' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_veriworld_control

/-- info: 'ProofDojo.NonVacuity.proofdojo_nonvacuity_witness_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.proofdojo_nonvacuity_witness_all

-- BugInjection H9 (4 theorems)

/-- info: 'ProofDojo.BugInjection.h9_vwc_clean_rejects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h9_vwc_clean_rejects

/-- info: 'ProofDojo.BugInjection.h9_vwc_buggy_accepts_exploit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h9_vwc_buggy_accepts_exploit

/-- info: 'ProofDojo.BugInjection.h9_vwc_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h9_vwc_disproof

/-- info: 'ProofDojo.BugInjection.h9_vwc_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h9_vwc_nonvacuous

-- Lab 6: GAR & Reflected FY Axiom Pins (22 theorems)

/-- info: 'ProofDojo.GarReflectedFy.gar_zero_credit_without_kernel_accept' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.gar_zero_credit_without_kernel_accept

/-- info: 'ProofDojo.GarReflectedFy.gar_sorry_detected_zero_credit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.gar_sorry_detected_zero_credit

/-- info: 'ProofDojo.GarReflectedFy.gar_reward_clamped_in_band' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.gar_reward_clamped_in_band

/-- info: 'ProofDojo.GarReflectedFy.gar_fusion_difficulty_monotone_and_bounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.gar_fusion_difficulty_monotone_and_bounded

/-- info: 'ProofDojo.GarReflectedFy.gar_zero_sum_band_conservation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.gar_zero_sum_band_conservation

/-- info: 'ProofDojo.GarReflectedFy.gar_multi_round_budget_conservation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.gar_multi_round_budget_conservation

/-- info: 'ProofDojo.GarReflectedFy.reflected_fy_three_gap_identity_and_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.reflected_fy_three_gap_identity_and_nonneg

/-- info: 'ProofDojo.GarReflectedFy.reflected_fy_score_dominates_each_gap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.reflected_fy_score_dominates_each_gap

/-- info: 'ProofDojo.GarReflectedFy.reflected_fy_spo_plus_symmetric_lambda2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.reflected_fy_spo_plus_symmetric_lambda2

/-- info: 'ProofDojo.GarReflectedFy.reflected_fy_cures_naive_self_centering_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.reflected_fy_cures_naive_self_centering_witness

/-- info: 'ProofDojo.GarReflectedFy.reflected_fy_universal_refinement_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.reflected_fy_universal_refinement_bound

/-- info: 'ProofDojo.GarReflectedFy.split_conformal_finite_sample_coverage_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.split_conformal_finite_sample_coverage_bound

/-- info: 'ProofDojo.GarReflectedFy.split_conformal_monotone_in_k' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.split_conformal_monotone_in_k

/-- info: 'ProofDojo.GarReflectedFy.split_conformal_rejects_excess_tail' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.split_conformal_rejects_excess_tail

/-- info: 'ProofDojo.GarReflectedFy.nonvac_gar_admissible_round' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.nonvac_gar_admissible_round

/-- info: 'ProofDojo.GarReflectedFy.nonvac_gar_fused_task' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.nonvac_gar_fused_task

/-- info: 'ProofDojo.GarReflectedFy.nonvac_reflected_fy_instance' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.nonvac_reflected_fy_instance

/-- info: 'ProofDojo.GarReflectedFy.nonvac_split_conformal_calibrated' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.nonvac_split_conformal_calibrated

/-- info: 'ProofDojo.GarReflectedFy.disproof_m01_gar_credit_on_sorry' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.disproof_m01_gar_credit_on_sorry

/-- info: 'ProofDojo.GarReflectedFy.disproof_m02_gar_unclamped_reward' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.disproof_m02_gar_unclamped_reward

/-- info: 'ProofDojo.GarReflectedFy.disproof_m03_rfy_dropped_reflection' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.disproof_m03_rfy_dropped_reflection

/-- info: 'ProofDojo.GarReflectedFy.disproof_m04_split_conformal_weakened_denom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.GarReflectedFy.disproof_m04_split_conformal_weakened_denom

-- Lab 10: VeriWorldControl Six-Pillar Synthesis × Kernel #6 (12 theorems)

/-- info: 'ProofDojo.Labs.VeriWorldControl.vwc_os_cap_attenuation_and_exhaustion_halt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_os_cap_attenuation_and_exhaustion_halt

/-- info: 'ProofDojo.Labs.VeriWorldControl.vwc_os_safe_admit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_os_safe_admit_sound

/-- info: 'ProofDojo.Labs.VeriWorldControl.vwc_crypto_pq_pcs_heals_quantum_compromise' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_crypto_pq_pcs_heals_quantum_compromise

/-- info: 'ProofDojo.Labs.VeriWorldControl.vwc_crypto_pq_pcs_rejects_incomplete_or_replay' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_crypto_pq_pcs_rejects_incomplete_or_replay

/-- info: 'ProofDojo.Labs.VeriWorldControl.vwc_decent_pqc_tlog_quorum_and_compression' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_decent_pqc_tlog_quorum_and_compression

/-- info: 'ProofDojo.Labs.VeriWorldControl.vwc_decent_pqc_tlog_rejects_dup_or_equivocation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_decent_pqc_tlog_rejects_dup_or_equivocation

/-- info: 'ProofDojo.Labs.VeriWorldControl.vwc_learning_cls_rsi_dual_mdl_and_anchor' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_learning_cls_rsi_dual_mdl_and_anchor

/-- info: 'ProofDojo.Labs.VeriWorldControl.vwc_teaching_world_model_zpd_no_leak' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_teaching_world_model_zpd_no_leak

/-- info: 'ProofDojo.Labs.VeriWorldControl.vwc_oss_c3a_reproducible_zero_sorry' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_oss_c3a_reproducible_zero_sorry

/-- info: 'ProofDojo.Labs.VeriWorldControl.vwc_six_pillar_master_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_six_pillar_master_sound

/-- info: 'ProofDojo.Labs.VeriWorldControl.vwc_trusted_closure_kernel6_composition' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_trusted_closure_kernel6_composition

/-- info: 'ProofDojo.Labs.VeriWorldControl.vwc_six_pillar_non_separable_and_canonical' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_six_pillar_non_separable_and_canonical

-- Lab 11: Decentralized Cooperative Proof-Pool Reciprocity (16 theorems)

/-- info: 'ProofDojo.Labs.DecentCoopProofPool.coopPool_solo_dominance_breakeven_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_solo_dominance_breakeven_bridge

/-- info: 'ProofDojo.Labs.DecentCoopProofPool.coopPool_beats_solo_iff_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_beats_solo_iff_bridge

/-- info: 'ProofDojo.Labs.DecentCoopProofPool.coopPool_single_worker_never_dominates' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_single_worker_never_dominates

/-- info: 'ProofDojo.Labs.DecentCoopProofPool.coopPool_exact_breakeven_killed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_exact_breakeven_killed

/-- info: 'ProofDojo.Labs.DecentCoopProofPool.coopPool_sybil_two_way_invariance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_sybil_two_way_invariance

/-- info: 'ProofDojo.Labs.DecentCoopProofPool.coopPool_sybil_nway_invariance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_sybil_nway_invariance

/-- info: 'ProofDojo.Labs.DecentCoopProofPool.coopPool_sybil_pool_conservation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_sybil_pool_conservation

/-- info: 'ProofDojo.Labs.DecentCoopProofPool.coopPool_receipt_credit_deterministic_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_receipt_credit_deterministic_sound

/-- info: 'ProofDojo.Labs.DecentCoopProofPool.coopPool_advisor_non_interference_receipt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_advisor_non_interference_receipt

/-- info: 'ProofDojo.Labs.DecentCoopProofPool.coopPool_advisor_non_interference_k7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_advisor_non_interference_k7

/-- info: 'ProofDojo.Labs.DecentCoopProofPool.coopPool_receipt_unverified_zero_credit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_receipt_unverified_zero_credit

/-- info: 'ProofDojo.Labs.DecentCoopProofPool.coopPool_receipt_unclean_axioms_zero_credit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_receipt_unclean_axioms_zero_credit

/-- info: 'ProofDojo.Labs.DecentCoopProofPool.coopPool_six_pillar_super_convergence_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_six_pillar_super_convergence_bridge

/-- info: 'ProofDojo.Labs.DecentCoopProofPool.coopPool_super_convergence_rejects_os_host_write_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_super_convergence_rejects_os_host_write_bridge

/-- info: 'ProofDojo.Labs.DecentCoopProofPool.coopPool_super_convergence_rejects_unverified_receipt_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_super_convergence_rejects_unverified_receipt_bridge

/-- info: 'ProofDojo.Labs.DecentCoopProofPool.coopPool_super_convergence_rejects_k7_or_k6_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_super_convergence_rejects_k7_or_k6_bridge

-- Lab 12: CertKernelMPC OS seL4 CDT + F_{M_61} SPDZ + VCG Escrow (18 theorems)

/-- info: 'ProofDojo.Labs.CertMpcCdt.cdt_mint_non_amplifying_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.cdt_mint_non_amplifying_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.cdt_revoke_zero_dangling_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.cdt_revoke_zero_dangling_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.memfd_seal_immutable_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.memfd_seal_immutable_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.memfd_seal_rejects_unsealed_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.memfd_seal_rejects_unsealed_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.retype_split_disjoint_and_conserving_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.retype_split_disjoint_and_conserving_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.m61_lucas_primality_cert_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.m61_lucas_primality_cert_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.spdz_privacy_bijection_m61_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.spdz_privacy_bijection_m61_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.beaver_triple_m61_sound_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.beaver_triple_m61_sound_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.spdz_mac_forgery_detected_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.spdz_mac_forgery_detected_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.spdz_mac_honest_accepts_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.spdz_mac_honest_accepts_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.hybrid_combiner_requires_both_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.hybrid_combiner_requires_both_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.vcg_clarke_pivot_dsic_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.vcg_clarke_pivot_dsic_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.vcg_clarke_pivot_ir_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.vcg_clarke_pivot_ir_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.vcg_payment_bounded_by_bid_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.vcg_payment_bounded_by_bid_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.escrow_unique_honest_equilibrium_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.escrow_unique_honest_equilibrium_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.certkernel_mpc_learning_teaching_oss_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.certkernel_mpc_learning_teaching_oss_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.certkernel_mpc_six_pillar_sound_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.certkernel_mpc_six_pillar_sound_bridge

/-- info: 'ProofDojo.Labs.CertMpcCdt.certkernel_mpc_fail_closed_disproofs_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.certkernel_mpc_fail_closed_disproofs_bridge

-- Lab 13: Real-Code CVE Pedagogy Pillar 52 (21 theorems)

/-- info: 'ProofDojo.Labs.RealCodeCve.cve_anti_peek_commit_before_reveal_sound_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.cve_anti_peek_commit_before_reveal_sound_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.cve_anti_peek_rejects_hint_peek_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.cve_anti_peek_rejects_hint_peek_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.cve_anti_peek_rejects_sorry_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.cve_anti_peek_rejects_sorry_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.cve_anti_peek_rejects_wrong_bug_class_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.cve_anti_peek_rejects_wrong_bug_class_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.cve_mastery_zero_without_mutant_kill_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.cve_mastery_zero_without_mutant_kill_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.cve_mastery_bounded_by_cap_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.cve_mastery_bounded_by_cap_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.conformal_ceil_coverage_ge_target_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.conformal_ceil_coverage_ge_target_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.outer_fringe_schedule_sound_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.outer_fringe_schedule_sound_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.outer_fringe_rejects_missing_prereq_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.outer_fringe_rejects_missing_prereq_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.outer_fringe_rejects_already_mastered_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.outer_fringe_rejects_already_mastered_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.ioUring_cheri_admit_sound_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.ioUring_cheri_admit_sound_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.ioUring_cheri_rejects_bad_tag_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.ioUring_cheri_rejects_bad_tag_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.openMls_treekem_admit_sound_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.openMls_treekem_admit_sound_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.openMls_treekem_rejects_zombie_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.openMls_treekem_rejects_zombie_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.cometBft_quorum_merkle_sound_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.cometBft_quorum_merkle_sound_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.fsrs_retrievability_mono_sound_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.fsrs_retrievability_mono_sound_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.tuf_snapshot_pin_sound_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.tuf_snapshot_pin_sound_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.tuf_snapshot_rejects_rollback_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.tuf_snapshot_rejects_rollback_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.realCodeCveLab_full_admit_sound_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.realCodeCveLab_full_admit_sound_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.realCodeCve_trusted_release_sound_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.realCodeCve_trusted_release_sound_bridge

/-- info: 'ProofDojo.Labs.RealCodeCve.nonvac_lab13_real_code_cve_session_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.RealCodeCve.nonvac_lab13_real_code_cve_session_bridge

-- BugInjection H10-H12 (12 theorems)

/-- info: 'ProofDojo.BugInjection.h10_coop_sybil_clean_holds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h10_coop_sybil_clean_holds

/-- info: 'ProofDojo.BugInjection.h10_coop_sybil_buggy_amplifies' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h10_coop_sybil_buggy_amplifies

/-- info: 'ProofDojo.BugInjection.h10_coop_sybil_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h10_coop_sybil_disproof

/-- info: 'ProofDojo.BugInjection.h10_coop_sybil_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h10_coop_sybil_nonvacuous

/-- info: 'ProofDojo.BugInjection.h11_cert_mpc_clean_rejects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h11_cert_mpc_clean_rejects

/-- info: 'ProofDojo.BugInjection.h11_cert_mpc_buggy_accepts_exploit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h11_cert_mpc_buggy_accepts_exploit

/-- info: 'ProofDojo.BugInjection.h11_cert_mpc_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h11_cert_mpc_disproof

/-- info: 'ProofDojo.BugInjection.h11_cert_mpc_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h11_cert_mpc_nonvacuous

/-- info: 'ProofDojo.BugInjection.h12_cve_peek_clean_rejects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h12_cve_peek_clean_rejects

/-- info: 'ProofDojo.BugInjection.h12_cve_peek_buggy_accepts_exploit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h12_cve_peek_buggy_accepts_exploit

/-- info: 'ProofDojo.BugInjection.h12_cve_peek_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h12_cve_peek_disproof

/-- info: 'ProofDojo.BugInjection.h12_cve_peek_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h12_cve_peek_nonvacuous

-- Lab 11-13 NonVacuity Inhabitants (3 theorems)

/-- info: 'ProofDojo.NonVacuity.nonvac_decent_coop_proof_pool' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_decent_coop_proof_pool

/-- info: 'ProofDojo.NonVacuity.nonvac_cert_mpc_cdt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_cert_mpc_cdt

/-- info: 'ProofDojo.NonVacuity.nonvac_real_code_cve_pedagogy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_real_code_cve_pedagogy

/-- info: 'ProofDojo.NonVacuity.nonvac_pcek_lab14' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_pcek_lab14

/-- info: 'ProofDojo.NonVacuity.nonvac_pqc_attest_lab15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_pqc_attest_lab15

-- Lab 14: Proof-Carrying Execution Kernel Pillar 53 (24 theorems)

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_cap_attenuation_non_amplifying_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_cap_attenuation_non_amplifying_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_sandbox_admit_sound_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_sandbox_admit_sound_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_sandbox_rejects_unsealed_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_sandbox_rejects_unsealed_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_sandbox_rejects_cap_escalation_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_sandbox_rejects_cap_escalation_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_sandbox_rejects_no_seccomp_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_sandbox_rejects_no_seccomp_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_crypto_domain_preimage_disjoint_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_crypto_domain_preimage_disjoint_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_crypto_receipt_admit_sound_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_crypto_receipt_admit_sound_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_crypto_receipt_rejects_malleable_s_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_crypto_receipt_rejects_malleable_s_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_crypto_receipt_rejects_wrong_domain_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_crypto_receipt_rejects_wrong_domain_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_quorum_honest_overlap_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_quorum_honest_overlap_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_quorum_honest_overlap_general_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_quorum_honest_overlap_general_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_quorum_admit_sound_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_quorum_admit_sound_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_rejects_duplicate_witness_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_rejects_duplicate_witness_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_rejects_stale_rollback_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_rejects_stale_rollback_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_fsrs_next_stability_mono_and_capped_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_fsrs_next_stability_mono_and_capped_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_fsrs_lapse_bounds_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_fsrs_lapse_bounds_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_learning_mastery_admit_sound_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_learning_mastery_admit_sound_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_learning_rejects_missing_prereq_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_learning_rejects_missing_prereq_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_teaching_gate_admit_sound_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_teaching_gate_admit_sound_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_teaching_counterexample_before_proof_unlock_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_teaching_counterexample_before_proof_unlock_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_oss_palomar7_admit_sound_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_oss_palomar7_admit_sound_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_bundle_pedagogy_mastery_coupled_sound_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_bundle_pedagogy_mastery_coupled_sound_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_trusted_release_admit_sound_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_trusted_release_admit_sound_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.nonvac_lab14_pcek_bundle_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.nonvac_lab14_pcek_bundle_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_ed25519_basepoint_on_curve_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_ed25519_basepoint_on_curve_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_ed25519_identity_on_curve_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_ed25519_identity_on_curve_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_ed25519_strict_admit_rejects_malleable_s_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_ed25519_strict_admit_rejects_malleable_s_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_rfc6962_merkle_inclusion_verified_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_rfc6962_merkle_inclusion_verified_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_rfc6962_merkle_tamper_rejected_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_rfc6962_merkle_tamper_rejected_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_vm_terminates_within_fuel_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_vm_terminates_within_fuel_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_vm_canonical_prog1_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_vm_canonical_prog1_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_vm_canonical_prog2_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_vm_canonical_prog2_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_vm_zero_fuel_out_of_fuel_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_vm_zero_fuel_out_of_fuel_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_triple_jail_sound_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_triple_jail_sound_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_oss_palomar8_admit_sound_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_oss_palomar8_admit_sound_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_six_pillar_master_sound_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_six_pillar_master_sound_bridge

/-- info: 'ProofDojo.Labs.ProofCarryingExecKernel.pcek_nonvacuous_canonical_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_nonvacuous_canonical_bridge

-- BugInjection H13 Disproofs & 6 Non-Separability Ablations (10 theorems)

/-- info: 'ProofDojo.BugInjection.h13_pcek_clean_rejects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h13_pcek_clean_rejects

/-- info: 'ProofDojo.BugInjection.h13_pcek_buggy_accepts_exploit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h13_pcek_buggy_accepts_exploit

/-- info: 'ProofDojo.BugInjection.h13_pcek_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h13_pcek_disproof

/-- info: 'ProofDojo.BugInjection.h13_pcek_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h13_pcek_nonvacuous

/-- info: 'ProofDojo.BugInjection.h13_pcek_ablation_1_os_unsealed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h13_pcek_ablation_1_os_unsealed

/-- info: 'ProofDojo.BugInjection.h13_pcek_ablation_2_crypto_malleable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h13_pcek_ablation_2_crypto_malleable

/-- info: 'ProofDojo.BugInjection.h13_pcek_ablation_3_decent_dup_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h13_pcek_ablation_3_decent_dup_witness

/-- info: 'ProofDojo.BugInjection.h13_pcek_ablation_4_learning_missing_prereq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h13_pcek_ablation_4_learning_missing_prereq

/-- info: 'ProofDojo.BugInjection.h13_pcek_ablation_5_teaching_skip_counterexample' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h13_pcek_ablation_5_teaching_skip_counterexample

/-- info: 'ProofDojo.BugInjection.h13_pcek_ablation_6_oss_k6_smuggle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h13_pcek_ablation_6_oss_k6_smuggle

-- Lab 15: NIST FIPS 203 ML-KEM + Proof-Carrying Attestation Pillar 54 (20 theorems)

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_barrett_compress_exact_all_d_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_barrett_compress_exact_all_d_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_decompress_compress_distortion_bound_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_decompress_compress_distortion_bound_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_noise_margin_recovery_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_noise_margin_recovery_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_noise_margin_sharp_flip_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_noise_margin_sharp_flip_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_barrett_d10_bias_mutant_witness_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_barrett_d10_bias_mutant_witness_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_ek_canonical_iff_lt_3329_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_ek_canonical_iff_lt_3329_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_ek_rejects_noncanonical_witness_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_ek_rejects_noncanonical_witness_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_fo_select_valid_returns_kbar_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_fo_select_valid_returns_kbar_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_fo_select_tampered_returns_implicit_reject_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_fo_select_tampered_returns_implicit_reject_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_rfc6962_leaf_node_disjoint_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_rfc6962_leaf_node_disjoint_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_dsse_pae_distinct_type_len_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_dsse_pae_distinct_type_len_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_bft_distinct_witness_quorum_overlap_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_bft_distinct_witness_quorum_overlap_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_attest_admit_sound_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_attest_admit_sound_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_attest_rejects_kyberslash_div_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_attest_rejects_kyberslash_div_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_attest_rejects_underquorum_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_attest_rejects_underquorum_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_attest_rejects_k8_vacuity_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_attest_rejects_k8_vacuity_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_socratic_peek_forfeits_credit_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_socratic_peek_forfeits_credit_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_socratic_anti_peek_monotone_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_socratic_anti_peek_monotone_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_master_bundle_pedagogy_coupled_sound_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_master_bundle_pedagogy_coupled_sound_bridge

/-- info: 'ProofDojo.Labs.PqcProofAttest.pqc_master_nonvacuous_canonical_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_master_nonvacuous_canonical_bridge

-- BugInjection H14 Disproofs & 4 Non-Separability Ablations (8 theorems)

/-- info: 'ProofDojo.BugInjection.h14_pqc_clean_rejects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h14_pqc_clean_rejects

/-- info: 'ProofDojo.BugInjection.h14_pqc_buggy_accepts_exploit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h14_pqc_buggy_accepts_exploit

/-- info: 'ProofDojo.BugInjection.h14_pqc_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h14_pqc_disproof

/-- info: 'ProofDojo.BugInjection.h14_pqc_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h14_pqc_nonvacuous

/-- info: 'ProofDojo.BugInjection.h14_pqc_ablation_1_kyberslash_div' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h14_pqc_ablation_1_kyberslash_div

/-- info: 'ProofDojo.BugInjection.h14_pqc_ablation_2_noncanon_ek' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h14_pqc_ablation_2_noncanon_ek

/-- info: 'ProofDojo.BugInjection.h14_pqc_ablation_3_bft_underquorum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h14_pqc_ablation_3_bft_underquorum

/-- info: 'ProofDojo.BugInjection.h14_pqc_ablation_4_socratic_peek' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h14_pqc_ablation_4_socratic_peek

end ProofDojo.Challenge
