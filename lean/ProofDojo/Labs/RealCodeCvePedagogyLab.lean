/-
  ProofDojo.Labs.RealCodeCvePedagogyLab — Lab 13 (Unified 6-Pillar Flagship Real-Code CVE Pedagogy):
  Proof-Carrying Real-Code CVE Diagnosis & Repair Curriculum spanning all 6 Core Mission Pillars
  (`IoUringCodeCert`, `OpenMlsCodeCert`, `CometBftCodeCert`, `FsrsCodeCert`, `DecompVault/TUF`)
  with Pillar 51 Anti-Peek Commit-Before-Reveal, Doignon-Falmagne Outer-Fringe Scheduling,
  Exact Rational Split-Conformal Coverage `ceil((1-alpha)*(n+1))/(n+1) >= 1-alpha`, Wilson ZPD,
  and Kernel #6 (`TrustedClosure`) release composition.

  CRITICAL DUAL-TCB RULE: Consumes Pillar 52 (`ConstellationCore.RealCodeCvePedagogy`) directly
  from vendored `Vendor.ConstellationCoreSingle` (`0` duplicated `ProofDojo/Spec/` LOC!).
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}.
  Palomar Kernel #6 Isolation: ZERO `def`/`structure`/`inductive` in this file.
-/
import Vendor.ConstellationCoreSingle

namespace ProofDojo.Labs.RealCodeCve

open ConstellationCore.RealCodeCvePedagogy
open ConstellationCore.UniversalSixPillarBridge
open ConstellationCore.TrustedClosure

/-- Anti-Peek Commit-Before-Reveal soundness bridged directly from Pillar 52. -/
theorem cve_anti_peek_commit_before_reveal_sound_bridge (a : CveDrillAttempt)
    (h : cveAntiPeekOk a = true) :
    a.commitReveal.commitRound < a.commitReveal.revealRound ∧
    a.commitReveal.attemptCommitDigest = a.commitReveal.expectedCommitDigest ∧
    a.commitReveal.preCommitHintPeeks = 0 ∧
    a.commitReveal.cltLoad ≤ a.commitReveal.cltBudget ∧
    a.sorryCount = 0 ∧
    a.bugClassCode = a.expectedBugClassCode ∧
    a.pillarPatchOk = true :=
  cve_anti_peek_commit_before_reveal_sound a h

/-- Peeking at any hint before committing (`0 < preCommitHintPeeks`) fails gate & zeroes mastery. -/
theorem cve_anti_peek_rejects_hint_peek_bridge (a : CveDrillAttempt)
    (hpeek : 0 < a.commitReveal.preCommitHintPeeks) :
    cveAntiPeekOk a = false ∧ cveAwardedMastery a = 0 :=
  cve_anti_peek_rejects_hint_peek a hpeek

/-- Any `sorry` in the learner's submission (`0 < sorryCount`) fails gate & zeroes mastery credit. -/
theorem cve_anti_peek_rejects_sorry_bridge (a : CveDrillAttempt) (hsorry : 0 < a.sorryCount) :
    cveAntiPeekOk a = false ∧ cveAwardedMastery a = 0 :=
  cve_anti_peek_rejects_sorry a hsorry

/-- Misdiagnosing the CVE bug class (`bugClassCode ≠ expectedBugClassCode`) zeroes mastery credit. -/
theorem cve_anti_peek_rejects_wrong_bug_class_bridge (a : CveDrillAttempt)
    (hne : a.bugClassCode ≠ a.expectedBugClassCode) :
    cveAntiPeekOk a = false ∧ cveAwardedMastery a = 0 :=
  cve_anti_peek_rejects_wrong_bug_class a hne

/-- Failing to kill a real-code CVE mutant unconditionally yields zero mastery credit. -/
theorem cve_mastery_zero_without_mutant_kill_bridge (a : CveDrillAttempt)
    (hno : a.commitReveal.mutantKilled = false) :
    cveAwardedMastery a = 0 :=
  cve_mastery_zero_without_mutant_kill a hno

/-- Mastery credit is always bounded by `maxMasteryDelta`. -/
theorem cve_mastery_bounded_by_cap_bridge (a : CveDrillAttempt) :
    cveAwardedMastery a ≤ a.commitReveal.maxMasteryDelta :=
  cve_mastery_bounded_by_cap a

/-- Exact Rational Split-Conformal Coverage Bound: `ceil((1 - alpha) * (n + 1)) / (n + 1) >= 1 - alpha`. -/
theorem conformal_ceil_coverage_ge_target_bridge (calN alphaNum alphaDen : Nat)
    (hden : 1 ≤ alphaDen) :
    (alphaDen - alphaNum) * (calN + 1) ≤
      conformalMinCovered calN alphaNum alphaDen * alphaDen :=
  conformal_ceil_coverage_ge_target calN alphaNum alphaDen hden

/-- Doignon-Falmagne Outer-Fringe + Split-Conformal + Wilson ZPD scheduler soundness. -/
theorem outer_fringe_schedule_sound_bridge (s : OuterFringeSchedule)
    (h : outerFringeZpdAdmit s = true) :
    fringeMissingPrereqs s = 0 ∧
    0 < s.targetSkillBit ∧
    fringeTargetMastered s = 0 ∧
    (s.alphaDen - s.alphaNum) * (s.calN + 1) ≤
      conformalMinCovered s.calN s.alphaNum s.alphaDen * s.alphaDen ∧
    s.zpdMinBps ≤ s.pLoBps ∧
    s.pLoBps ≤ s.pHatBps ∧
    s.pHatBps ≤ s.pHiBps ∧
    s.pHiBps ≤ s.zpdMaxBps :=
  outer_fringe_schedule_sound s h

/-- Missing any prerequisite bit blocks Doignon-Falmagne outer-fringe admission. -/
theorem outer_fringe_rejects_missing_prereq_bridge (s : OuterFringeSchedule)
    (hmiss : 0 < fringeMissingPrereqs s) :
    outerFringeZpdAdmit s = false :=
  outer_fringe_rejects_missing_prereq s hmiss

/-- Already-mastered skills are excluded from the outer fringe. -/
theorem outer_fringe_rejects_already_mastered_bridge (s : OuterFringeSchedule)
    (hmast : 0 < fringeTargetMastered s) :
    outerFringeZpdAdmit s = false :=
  outer_fringe_rejects_already_mastered s hmast

/-- Pillar 1 (OS — IoUringCodeCert): CHERI tag integrity & ring-buffer bounds soundness. -/
theorem ioUring_cheri_admit_sound_bridge (ringEntries headIdx tailIdx capLen capTag : Nat)
    (h : ioUringCheriOk ringEntries headIdx tailIdx capLen capTag = true) :
    1 ≤ ringEntries ∧ headIdx < ringEntries ∧ tailIdx < ringEntries ∧ capTag = 1 ∧ tailIdx < capLen :=
  ioUring_cheri_admit_sound ringEntries headIdx tailIdx capLen capTag h

/-- Pillar 1 negative bound: invalid CHERI capability tag (`capTag ≠ 1`) fails closed. -/
theorem ioUring_cheri_rejects_bad_tag_bridge (ringEntries headIdx tailIdx capLen capTag : Nat)
    (hbad : capTag ≠ 1) :
    ioUringCheriOk ringEntries headIdx tailIdx capLen capTag = false :=
  ioUring_cheri_rejects_bad_tag ringEntries headIdx tailIdx capLen capTag hbad

/-- Pillar 2 (Crypto — OpenMlsCodeCert): TreeKEM parent-hash, ratchet monotonicity, 0 zombies & strict epoch advance. -/
theorem openMls_treekem_admit_sound_bridge (parentHashOk ratchetMono : Bool)
    (zombieLeaves epochPrev epochNext : Nat)
    (h : openMlsTreeKemOk parentHashOk ratchetMono zombieLeaves epochPrev epochNext = true) :
    parentHashOk = true ∧ ratchetMono = true ∧ zombieLeaves = 0 ∧ epochNext = epochPrev + 1 :=
  openMls_treekem_admit_sound parentHashOk ratchetMono zombieLeaves epochPrev epochNext h

/-- Pillar 2 negative bound: zombie leaves (`0 < zombieLeaves`) fail closed. -/
theorem openMls_treekem_rejects_zombie_bridge (parentHashOk ratchetMono : Bool)
    (zombieLeaves epochPrev epochNext : Nat) (hz : 0 < zombieLeaves) :
    openMlsTreeKemOk parentHashOk ratchetMono zombieLeaves epochPrev epochNext = false :=
  openMls_treekem_rejects_zombie parentHashOk ratchetMono zombieLeaves epochPrev epochNext hz

/-- Pillar 3 (Decentralized — CometBftCodeCert): `3f < n`, `> 2n/3` honest quorum overlap & `0x00`/`0x01` Merkle tag separation. -/
theorem cometBft_quorum_merkle_sound_bridge
    (n f q1 q2 overlap leafTag innerTag : Nat)
    (payload leftHash rightHash : List Nat)
    (h : cometBftQuorumMerkleOk n f q1 q2 leafTag innerTag = true)
    (hInc : q1 + q2 ≤ n + overlap) :
    f < overlap ∧ leafTag = 0 ∧ innerTag = 1 ∧
    (0 : Nat) :: payload ≠ (1 : Nat) :: (leftHash ++ rightHash) :=
  cometBft_quorum_merkle_sound n f q1 q2 overlap leafTag innerTag payload leftHash rightHash h hInc

/-- Pillar 4 (Learning — FsrsCodeCert): FSRS-6 retrievability non-increasing in elapsed time & bounded stability. -/
theorem fsrs_retrievability_mono_sound_bridge (t1 t2 ret1Bps ret2Bps stabBps minStabBps maxStabBps : Nat)
    (h : fsrsRetrievabilityOk t1 t2 ret1Bps ret2Bps stabBps minStabBps maxStabBps = true) :
    t1 ≤ t2 ∧ ret2Bps ≤ ret1Bps ∧ ret1Bps ≤ 10000 ∧ 1 ≤ minStabBps ∧ minStabBps ≤ stabBps ∧ stabBps ≤ maxStabBps :=
  fsrs_retrievability_mono_sound t1 t2 ret1Bps ret2Bps stabBps minStabBps maxStabBps h

/-- Pillar 5 (Open Source — DecompVault/TUF): snapshot SHA pin, strict anti-rollback & non-expiry. -/
theorem tuf_snapshot_pin_sound_bridge (prevVer newVer tsExpiry nowTime : Nat) (shaPinned : Bool)
    (h : tufSnapshotPinOk prevVer newVer tsExpiry nowTime shaPinned = true) :
    shaPinned = true ∧ prevVer < newVer ∧ nowTime < tsExpiry :=
  tuf_snapshot_pin_sound prevVer newVer tsExpiry nowTime shaPinned h

/-- Pillar 5 negative bound: snapshot version rollback (`newVer ≤ prevVer`) fails closed. -/
theorem tuf_snapshot_rejects_rollback_bridge (prevVer newVer tsExpiry nowTime : Nat) (shaPinned : Bool)
    (hroll : newVer ≤ prevVer) :
    tufSnapshotPinOk prevVer newVer tsExpiry nowTime shaPinned = false :=
  tuf_snapshot_rejects_rollback prevVer newVer tsExpiry nowTime shaPinned hroll

/-- Flagship Lab 13 Composition Theorem: passing `realCodeCveSessionAdmit` certifies `RealCodeCveSessionSpec`. -/
theorem realCodeCveLab_full_admit_sound_bridge (a : CveDrillAttempt) (s : OuterFringeSchedule)
    (h : realCodeCveSessionAdmit a s = true) :
    RealCodeCveSessionSpec a s :=
  realCodeCveLab_full_admit_sound a s h

/-- Pillar 52 + Pillar 24 (`TrustedClosure` Kernel #6) release composition theorem. -/
theorem realCodeCve_trusted_release_sound_bridge
    (a : CveDrillAttempt) (s : OuterFringeSchedule) (inp : QedLeafInputs)
    (h : realCodeCveTrustedReleaseAdmit a s inp = true) :
    RealCodeCveSessionSpec a s ∧
    inp.smuggledCount = 0 ∧ inp.axiomStubs = 0 ∧
    inp.incompleteCount = 0 ∧ inp.forbiddenAxioms = 0 :=
  realCodeCve_trusted_release_sound a s inp h

/-- Concrete non-vacuity witness for Lab 13 (`cveAwardedMastery = 15`, all 5 real-code pillars inhabited). -/
theorem nonvac_lab13_real_code_cve_session_bridge :
    realCodeCveSessionAdmit canonicalLab10Attempt canonicalLab10Schedule = true ∧
    cveAwardedMastery canonicalLab10Attempt = 15 ∧
    ioUringCheriOk 64 2 5 32 1 = true ∧
    openMlsTreeKemOk true true 0 7 8 = true ∧
    cometBftQuorumMerkleOk 7 2 5 5 0 1 = true ∧
    fsrsRetrievabilityOk 3 7 8800 7900 1400 100 36500 = true ∧
    tufSnapshotPinOk 11 12 2000 1500 true = true :=
  nonvac_lab10_real_code_cve_session

end ProofDojo.Labs.RealCodeCve
