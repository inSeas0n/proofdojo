/-
  Challenge.lean — Palomar Mirror of All 175 Audited ProofDojo v0.4.0 Theorems & Exact Axiom Pins
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Every audited theorem across Pedagogy/ZPD, all 10 security & learning labs (Landlock, FROST,
  MLS TreeKEM, Linux eBPF ALU32, BFT 3f+1 Quorum, GAR & Reflected Fenchel-Young Calibration,
  VeriEpoch Confidential Realm+WASI, C2SP+PeerDAS, Anytime-Valid e-Process RLVR+Q-Matrix ZPD,
  and Wave 92 CertKernelMPC seL4 CDT/memfd_seal/SPDZ-M61/VCG), BugInjection H1-H10 & M01-M04,
  and NonVacuity is restated with its exact unabbreviated type and pinned via
  `#guard_msgs (whitespace := lax) in #print axioms` confirming axiom ceiling strictly <= {propext}.
-/
import ProofDojo

open ProofDojo.Spec
open ProofDojo.Pedagogy
open ProofDojo.Labs.OsLandlock
open ProofDojo.Labs.CryptoFrost
open ProofDojo.Labs.DecentMls
open ProofDojo.Labs.OsEbpfAlu32
open ProofDojo.Labs.DecentBftQuorum
open ProofDojo.GarReflectedFy
open ProofDojo.Labs.OsRealmWasi
open ProofDojo.Labs.DecentC2spPeerDas
open ProofDojo.Labs.LearningRlvrZpd
open ProofDojo.Labs.CertMpcCdt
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

/-! ## Lab 6: GAR (`arXiv:2510.11769`) & Reflected Fenchel-Young Calibration (`arXiv:2612.30058`) (22 Theorems) -/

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

/-! ## Lab 10 (Wave 92 CertKernelMPC): seL4 CDT + memfd_seal 0xF + F_{M_61} SPDZ + VCG DSIC (29 Theorems) -/

example (parentRights mask : Nat) :
    rightsSubset (cdtMintRights parentRights mask) parentRights = true :=
  cdtMint_non_amplifying parentRights mask

example (parentRights mask1 mask2 : Nat) :
    rightsSubset (cdtMintRights (cdtMintRights parentRights mask1) mask2) parentRights = true :=
  cdtMint_transitive_non_amplifying parentRights mask1 mask2

example (nodes : List CdtNode) (targetId : Nat) :
    (cdtRevoke nodes targetId).length = nodes.length :=
  cdtRevoke_preserves_length nodes targetId

example (nodes : List CdtNode) (targetId : Nat) :
    cdtNoDanglingAliases (cdtRevoke nodes targetId) targetId = true :=
  cdtRevoke_zero_dangling nodes targetId

example (mask : Nat) (h : memfdSealsComplete mask = true) :
    memfdWritePermitted mask = false :=
  memfdSealsComplete_blocks_write mask h

example (mask : Nat) (h : memfdSealsComplete mask = true) :
    memfdResizePermitted mask = false :=
  memfdSealsComplete_blocks_resize mask h

example (mask : Nat) (h : memfdSealsComplete mask = true) :
    memfdResealPermitted mask = false :=
  memfdSealsComplete_blocks_reseal mask h

example (allowSeal : Bool) (sealMask payloadLen maxLen : Nat)
    (h : memfdCodePageAdmit allowSeal sealMask payloadLen maxLen = true) :
    memfdWritePermitted sealMask = false ∧
    memfdResizePermitted sealMask = false ∧
    memfdResealPermitted sealMask = false :=
  memfdCodePageAdmit_implies_immutable allowSeal sealMask payloadLen maxLen h

example (allowSeal : Bool) (sealMask payloadLen maxLen : Nat) (hlt : sealMask < 15) :
    memfdCodePageAdmit allowSeal sealMask payloadLen maxLen = false :=
  memfdCodePageAdmit_rejects_unsealed allowSeal sealMask payloadLen maxLen hlt

example (s : CertMpcCdtState) (h : certMpcOsAdmit s = true) :
    CdtMemfdSpec s.allowSeal s.payloadLen s.maxLen
      (memfdWritePermitted s.sealMask)
      (memfdResizePermitted s.sealMask)
      (memfdResealPermitted s.sealMask)
      (rightsSubset s.claimedChildRights s.parentRights)
      (cdtNoDanglingAliases (cdtRevoke s.cdtNodes s.revokeTarget) s.revokeTarget) :=
  certMpcOsAdmit_sound s h

example : M61 = 2 ^ 61 - 1 :=
  m61_eq_pow61_sub1

example (p a b c x y : Nat) (hp : 0 < p) (hc : c % p = (a * b) % p) :
    beaverEvalMod p a b c x y = (x * y) % p :=
  beaver_triple_mod_sound p a b c x y hp hc

example (a b c x y : Nat) (hc : c % M61 = (a * b) % M61) :
    beaverEvalMod M61 a b c x y = (x * y) % M61 :=
  beaver_triple_m61_sound a b c x y hc

example (p alpha alphaInv delta : Nat)
    (hunit : (alpha * alphaInv) % p = 1) (hdelta_pos : 0 < delta) (hdelta_lt : delta < p) :
    (alpha * delta) % p ≠ 0 :=
  spdz_mac_forgery_nonzero p alpha alphaInv delta hunit hdelta_pos hdelta_lt

example (alpha alphaInv delta : Nat)
    (hunit : (alpha * alphaInv) % M61 = 1) (hdelta_pos : 0 < delta) (hdelta_lt : delta < M61) :
    (alpha * delta) % M61 ≠ 0 :=
  spdz_mac_m61_forgery_nonzero alpha alphaInv delta hunit hdelta_pos hdelta_lt

example (p alpha alphaInv x delta : Nat)
    (hp : 1 < p) (hunit : (alpha * alphaInv) % p = 1)
    (hdelta_pos : 0 < delta) (hdelta_lt : delta < p) :
    (alpha * ((x + delta) % p)) % p ≠ (alpha * x) % p :=
  spdz_mac_forgery_detected p alpha alphaInv x delta hp hunit hdelta_pos hdelta_lt

example (p alpha openedVal : Nat) :
    spdzMacCheck p alpha openedVal ((alpha * openedVal) % p) = true :=
  spdz_mac_honest_accepts p alpha openedVal

example (s : CertMpcCdtState) (h : certMpcCryptoAdmit s = true) :
    SpdzM61Spec M61 s.a s.b s.c s.x s.y s.alpha s.openedVal s.openedMac
      (beaverEvalMod M61 s.a s.b s.c s.x s.y) :=
  certMpcCryptoAdmit_sound s h

example (trueVal altBid wOtherOut wOtherIn : Nat) (hle : wOtherIn ≤ wOtherOut) :
    vcgUtilityInt trueVal altBid wOtherOut wOtherIn ≤
    vcgUtilityInt trueVal trueVal wOtherOut wOtherIn :=
  vcg_clarke_pivot_dsic trueVal altBid wOtherOut wOtherIn hle

example (trueVal wOtherOut wOtherIn : Nat) :
    (0 : Int) ≤ vcgUtilityInt trueVal trueVal wOtherOut wOtherIn :=
  vcg_clarke_pivot_ir trueVal wOtherOut wOtherIn

example (bid wOtherOut wOtherIn : Nat) (hw : vcgWins bid wOtherOut wOtherIn = true) :
    vcgPayment bid wOtherOut wOtherIn ≤ bid :=
  vcg_payment_bounded_by_bid bid wOtherOut wOtherIn hw

example (s : CertMpcCdtState) (h : certMpcVcgAdmit s = true) :
    VcgDsicSpec s.wOtherIn s.wOtherOut
      (vcgUtilityInt s.trueVal s.trueVal s.wOtherOut s.wOtherIn)
      (vcgUtilityInt s.trueVal s.altBid s.wOtherOut s.wOtherIn) :=
  certMpcVcgAdmit_sound s h

example (s : CertMpcCdtState) (h : certMpcCdtAdmit s = true) :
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
      (vcgUtilityInt s.trueVal s.altBid s.wOtherOut s.wOtherIn) :=
  certMpcCdtAdmit_sound s h

example (s : CertMpcCdtState) (hlt : s.sealMask < 15) :
    certMpcOsAdmit s = false :=
  certMpcOsAdmit_rejects_unsealed s hlt

example (s : CertMpcCdtState) (h : s.allowSeal = false) :
    certMpcOsAdmit s = false :=
  certMpcOsAdmit_rejects_no_allow_seal s h

example (s : CertMpcCdtState)
    (hneq : (s.alpha * s.openedVal) % M61 ≠ s.openedMac % M61) :
    certMpcCryptoAdmit s = false :=
  certMpcCryptoAdmit_rejects_forged_mac s hneq

example (s : CertMpcCdtState) (hlt : s.wOtherOut < s.wOtherIn) :
    certMpcVcgAdmit s = false :=
  certMpcVcgAdmit_rejects_inverted_ext s hlt

example (s : CertMpcCdtState) (hlt : s.sealMask < 15) :
    certMpcCdtAdmit s = false :=
  certMpcCdtAdmit_rejects_unsealed s hlt

example (s : CertMpcCdtState)
    (hneq : (s.alpha * s.openedVal) % M61 ≠ s.openedMac % M61) :
    certMpcCdtAdmit s = false :=
  certMpcCdtAdmit_rejects_forged_mac s hneq

/-! ## BugInjection H1–H10 Disproofs & Non-Vacuity Separations (40 Theorems) -/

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

example : certMpcRejectsExploit certMpcCdtAdmit h9Witness = true :=
  h9_cert_mpc_os_clean_rejects

example : certMpcRejectsExploit buggyCertMpcOsAdmit h9Witness = false :=
  h9_cert_mpc_os_buggy_accepts_exploit

example : ¬ (∀ s : CertMpcCdtState, certMpcRejectsExploit buggyCertMpcOsAdmit s = true) :=
  h9_cert_mpc_os_disproof

example : certMpcRejectsExploit certMpcCdtAdmit ≠ certMpcRejectsExploit buggyCertMpcOsAdmit :=
  h9_cert_mpc_os_nonvacuous

example : certMpcRejectsExploit certMpcCdtAdmit h10Witness = true :=
  h10_cert_mpc_spdz_clean_rejects

example : certMpcRejectsExploit buggyCertMpcSpdzVcgAdmit h10Witness = false :=
  h10_cert_mpc_spdz_buggy_accepts_exploit

example : ¬ (∀ s : CertMpcCdtState, certMpcRejectsExploit buggyCertMpcSpdzVcgAdmit s = true) :=
  h10_cert_mpc_spdz_disproof

example : certMpcRejectsExploit certMpcCdtAdmit ≠ certMpcRejectsExploit buggyCertMpcSpdzVcgAdmit :=
  h10_cert_mpc_spdz_nonvacuous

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
    certMpcCdtAdmit validCertMpcCdtState = true ∧
    CdtMemfdSpec validCertMpcCdtState.allowSeal validCertMpcCdtState.payloadLen validCertMpcCdtState.maxLen
      (memfdWritePermitted validCertMpcCdtState.sealMask)
      (memfdResizePermitted validCertMpcCdtState.sealMask)
      (memfdResealPermitted validCertMpcCdtState.sealMask)
      (rightsSubset validCertMpcCdtState.claimedChildRights validCertMpcCdtState.parentRights)
      (cdtNoDanglingAliases (cdtRevoke validCertMpcCdtState.cdtNodes validCertMpcCdtState.revokeTarget)
        validCertMpcCdtState.revokeTarget) ∧
    SpdzM61Spec M61 validCertMpcCdtState.a validCertMpcCdtState.b validCertMpcCdtState.c
      validCertMpcCdtState.x validCertMpcCdtState.y validCertMpcCdtState.alpha
      validCertMpcCdtState.openedVal validCertMpcCdtState.openedMac
      (beaverEvalMod M61 validCertMpcCdtState.a validCertMpcCdtState.b validCertMpcCdtState.c
        validCertMpcCdtState.x validCertMpcCdtState.y) ∧
    VcgDsicSpec validCertMpcCdtState.wOtherIn validCertMpcCdtState.wOtherOut
      (vcgUtilityInt validCertMpcCdtState.trueVal validCertMpcCdtState.trueVal
        validCertMpcCdtState.wOtherOut validCertMpcCdtState.wOtherIn)
      (vcgUtilityInt validCertMpcCdtState.trueVal validCertMpcCdtState.altBid
        validCertMpcCdtState.wOtherOut validCertMpcCdtState.wOtherIn) :=
  nonvac_cert_mpc_cdt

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
    certMpcCdtAdmit validCertMpcCdtState = true :=
  proofdojo_nonvacuity_witness_all

/-! ## Strict Standard Axiom Pinning (175 Audited Theorems, strictly `<= {propext}`) -/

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

-- Lab 6: GAR (arXiv:2510.11769) & Reflected Fenchel-Young Calibration (arXiv:2612.30058) (22 theorems)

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

-- Lab 10 (Wave 92 CertKernelMPC): seL4 CDT + memfd_seal 0xF + F_{M_61} SPDZ + VCG DSIC (29 theorems)

/-- info: 'ProofDojo.Labs.CertMpcCdt.cdtMint_non_amplifying' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.cdtMint_non_amplifying

/-- info: 'ProofDojo.Labs.CertMpcCdt.cdtMint_transitive_non_amplifying' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.cdtMint_transitive_non_amplifying

/-- info: 'ProofDojo.Labs.CertMpcCdt.cdtRevoke_preserves_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.cdtRevoke_preserves_length

/-- info: 'ProofDojo.Labs.CertMpcCdt.cdtRevoke_zero_dangling' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.cdtRevoke_zero_dangling

/-- info: 'ProofDojo.Labs.CertMpcCdt.memfdSealsComplete_blocks_write' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.memfdSealsComplete_blocks_write

/-- info: 'ProofDojo.Labs.CertMpcCdt.memfdSealsComplete_blocks_resize' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.memfdSealsComplete_blocks_resize

/-- info: 'ProofDojo.Labs.CertMpcCdt.memfdSealsComplete_blocks_reseal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.memfdSealsComplete_blocks_reseal

/-- info: 'ProofDojo.Labs.CertMpcCdt.memfdCodePageAdmit_implies_immutable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.memfdCodePageAdmit_implies_immutable

/-- info: 'ProofDojo.Labs.CertMpcCdt.memfdCodePageAdmit_rejects_unsealed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.memfdCodePageAdmit_rejects_unsealed

/-- info: 'ProofDojo.Labs.CertMpcCdt.certMpcOsAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcOsAdmit_sound

/-- info: 'ProofDojo.Labs.CertMpcCdt.m61_eq_pow61_sub1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.m61_eq_pow61_sub1

/-- info: 'ProofDojo.Labs.CertMpcCdt.beaver_triple_mod_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.beaver_triple_mod_sound

/-- info: 'ProofDojo.Labs.CertMpcCdt.beaver_triple_m61_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.beaver_triple_m61_sound

/-- info: 'ProofDojo.Labs.CertMpcCdt.spdz_mac_forgery_nonzero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.spdz_mac_forgery_nonzero

/-- info: 'ProofDojo.Labs.CertMpcCdt.spdz_mac_m61_forgery_nonzero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.spdz_mac_m61_forgery_nonzero

/-- info: 'ProofDojo.Labs.CertMpcCdt.spdz_mac_forgery_detected' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.spdz_mac_forgery_detected

/-- info: 'ProofDojo.Labs.CertMpcCdt.spdz_mac_honest_accepts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.spdz_mac_honest_accepts

/-- info: 'ProofDojo.Labs.CertMpcCdt.certMpcCryptoAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcCryptoAdmit_sound

/-- info: 'ProofDojo.Labs.CertMpcCdt.vcg_clarke_pivot_dsic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.vcg_clarke_pivot_dsic

/-- info: 'ProofDojo.Labs.CertMpcCdt.vcg_clarke_pivot_ir' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.vcg_clarke_pivot_ir

/-- info: 'ProofDojo.Labs.CertMpcCdt.vcg_payment_bounded_by_bid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.vcg_payment_bounded_by_bid

/-- info: 'ProofDojo.Labs.CertMpcCdt.certMpcVcgAdmit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcVcgAdmit_sound

/-- info: 'ProofDojo.Labs.CertMpcCdt.certMpcCdtAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcCdtAdmit_sound

/-- info: 'ProofDojo.Labs.CertMpcCdt.certMpcOsAdmit_rejects_unsealed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcOsAdmit_rejects_unsealed

/-- info: 'ProofDojo.Labs.CertMpcCdt.certMpcOsAdmit_rejects_no_allow_seal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcOsAdmit_rejects_no_allow_seal

/-- info: 'ProofDojo.Labs.CertMpcCdt.certMpcCryptoAdmit_rejects_forged_mac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcCryptoAdmit_rejects_forged_mac

/-- info: 'ProofDojo.Labs.CertMpcCdt.certMpcVcgAdmit_rejects_inverted_ext' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcVcgAdmit_rejects_inverted_ext

/-- info: 'ProofDojo.Labs.CertMpcCdt.certMpcCdtAdmit_rejects_unsealed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcCdtAdmit_rejects_unsealed

/-- info: 'ProofDojo.Labs.CertMpcCdt.certMpcCdtAdmit_rejects_forged_mac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcCdtAdmit_rejects_forged_mac

-- BugInjection H1–H10 (40 theorems)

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

/-- info: 'ProofDojo.BugInjection.h9_cert_mpc_os_clean_rejects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h9_cert_mpc_os_clean_rejects

/-- info: 'ProofDojo.BugInjection.h9_cert_mpc_os_buggy_accepts_exploit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h9_cert_mpc_os_buggy_accepts_exploit

/-- info: 'ProofDojo.BugInjection.h9_cert_mpc_os_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h9_cert_mpc_os_disproof

/-- info: 'ProofDojo.BugInjection.h9_cert_mpc_os_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h9_cert_mpc_os_nonvacuous

/-- info: 'ProofDojo.BugInjection.h10_cert_mpc_spdz_clean_rejects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h10_cert_mpc_spdz_clean_rejects

/-- info: 'ProofDojo.BugInjection.h10_cert_mpc_spdz_buggy_accepts_exploit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h10_cert_mpc_spdz_buggy_accepts_exploit

/-- info: 'ProofDojo.BugInjection.h10_cert_mpc_spdz_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h10_cert_mpc_spdz_disproof

/-- info: 'ProofDojo.BugInjection.h10_cert_mpc_spdz_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.BugInjection.h10_cert_mpc_spdz_nonvacuous

-- Constructive Non-Vacuity Inhabitants (12 theorems)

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

/-- info: 'ProofDojo.NonVacuity.nonvac_cert_mpc_cdt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.nonvac_cert_mpc_cdt

/-- info: 'ProofDojo.NonVacuity.proofdojo_nonvacuity_witness_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ProofDojo.NonVacuity.proofdojo_nonvacuity_witness_all

end ProofDojo.Challenge
