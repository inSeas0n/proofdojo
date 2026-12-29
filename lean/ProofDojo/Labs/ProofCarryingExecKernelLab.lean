/-
  ProofDojo.Labs.ProofCarryingExecKernelLab — Lab 14 (Flagship v1.0.0 Unified 6-Pillar Kernel):
  Proof-Carrying Execution Kernel (Pillar 53, `ConstellationCore.ProofCarryingExecKernel`)
  uniting Linux `memfd_seal` (0xF) + seccomp-BPF + 8-bit capability attenuation, domain-separated
  SHA-256 (`"PCEK_V1\0"`) + strict RFC 8032 Ed25519 receipt verification, C2SP TLog 3f+1 / 2f+1
  Byzantine witness quorum with RFC 6962 `0x00`/`0x01` domain separation, exact integer FSRS
  stability & outer-fringe prerequisites, Counterexample-Before-Proof zero-leakage ZPD teaching
  unlock, Palomar 7/7 + Dual-TCB + zero-dep release gate, and ProofDojo `MasteryGateSpec` coupling.

  CRITICAL DUAL-TCB RULE: Consumes Pillar 53 (`ConstellationCore.ProofCarryingExecKernel`) directly
  from vendored `Vendor.ConstellationCoreSingle` (`0` duplicated `ProofDojo/Spec/` LOC!).
  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | <= {propext}.
  Palomar Kernel #6 Isolation: ZERO `def`/`structure`/`inductive` in this file.
-/
import Vendor.ConstellationCoreSingle
import ProofDojo.Spec.SecuritySpec
import ProofDojo.Spec.HoistedSpec
import ProofDojo.Proofs.PedagogyProofs

namespace ProofDojo.Labs.ProofCarryingExecKernel

open ConstellationCore.ProofCarryingExecKernel
open ConstellationCore.UniversalSixPillarBridge
open ConstellationCore.TrustedClosure
open ConstellationCore.RealCodeCvePedagogy

/-- Pillar 1 (OS): 8-bit capability attenuation (`parent &&& child`) is unconditionally non-amplifying. -/
theorem pcek_os_cap_attenuation_non_amplifying_bridge (parent child : Nat) :
    andNotBits 8 (effectiveCapMask parent child) parent = 0 ∧
    andNotBits 8 (effectiveCapMask parent child) child = 0 :=
  osCapAttenuation_non_amplifying parent child

/-- Pillar 1 (OS): Passing `osSandboxAdmit` guarantees `0xF` sealing, non-amplifying caps, NNP & seccomp. -/
theorem pcek_os_sandbox_admit_sound_bridge (s : OsSandboxState) (h : osSandboxAdmit s = true) :
    andBits 4 s.seals REQUIRED_SEALS = REQUIRED_SEALS ∧
    andNotBits 8 s.requestedCapMask (effectiveCapMask s.parentCapMask s.childCapMask) = 0 ∧
    andNotBits 8 (effectiveCapMask s.parentCapMask s.childCapMask) s.parentCapMask = 0 ∧
    andNotBits 8 (effectiveCapMask s.parentCapMask s.childCapMask) s.childCapMask = 0 ∧
    s.noNewPrivs = true ∧
    s.seccompEnabled = true ∧
    s.deniedSyscallsBlocked = true ∧
    s.sealedWriteDenied = true :=
  osSandboxAdmit_sound s h

/-- Pillar 1 negative bound: missing any `memfd` seal bit (`0xF`) unconditionally fails closed. -/
theorem pcek_os_sandbox_rejects_unsealed_bridge (s : OsSandboxState)
    (h : andBits 4 s.seals REQUIRED_SEALS ≠ REQUIRED_SEALS) :
    osSandboxAdmit s = false :=
  osSandbox_rejects_unsealed s h

/-- Pillar 1 negative bound: requesting any capability bit outside `effectiveCapMask` fails closed. -/
theorem pcek_os_sandbox_rejects_cap_escalation_bridge (s : OsSandboxState)
    (h : 0 < andNotBits 8 s.requestedCapMask (effectiveCapMask s.parentCapMask s.childCapMask)) :
    osSandboxAdmit s = false :=
  osSandbox_rejects_cap_escalation s h

/-- Pillar 1 negative bound: disabling seccomp-BPF unconditionally fails closed. -/
theorem pcek_os_sandbox_rejects_no_seccomp_bridge (s : OsSandboxState)
    (h : s.seccompEnabled = false) :
    osSandboxAdmit s = false :=
  osSandbox_rejects_no_seccomp s h

/-- Pillar 2 (Crypto): Distinct equal-length domain tags produce disjoint SHA-256 preimages. -/
theorem pcek_crypto_domain_preimage_disjoint_bridge {t1 t2 m1 m2 : List Nat}
    (hlen : t1.length = t2.length) (hne : t1 ≠ t2) :
    domainSeparatedPayload t1 m1 ≠ domainSeparatedPayload t2 m2 :=
  domain_separated_preimage_disjoint hlen hne

/-- Pillar 2 (Crypto): Passing `cryptoReceiptAdmit` certifies 64B sig, 32B pubkey, canonical `S`, curve & cofactor. -/
theorem pcek_crypto_receipt_admit_sound_bridge (c : CryptoReceiptState)
    (h : cryptoReceiptAdmit c = true) :
    c.sigLen = 64 ∧
    c.pubKeyLen = 32 ∧
    c.domainTagOk = true ∧
    c.sCanonical = true ∧
    c.pointOnCurve = true ∧
    c.cofactorClear = true ∧
    c.ed25519Verified = true ∧
    c.digestMatches = true :=
  cryptoReceiptAdmit_sound c h

/-- Pillar 2 negative bound: malleable Ed25519 scalar (`sCanonical = false`) fails closed. -/
theorem pcek_crypto_receipt_rejects_malleable_s_bridge (c : CryptoReceiptState)
    (h : c.sCanonical = false) :
    cryptoReceiptAdmit c = false :=
  cryptoReceipt_rejects_malleable_s c h

/-- Pillar 2 negative bound: domain-tag mismatch (`domainTagOk = false`) fails closed. -/
theorem pcek_crypto_receipt_rejects_wrong_domain_bridge (c : CryptoReceiptState)
    (h : c.domainTagOk = false) :
    cryptoReceiptAdmit c = false :=
  cryptoReceipt_rejects_wrong_domain c h

/-- Pillar 3 (Decentralized): Tight `n = 3f+1` witness quorums `q1, q2 >= 2f+1` share `>= f+1` witnesses. -/
theorem pcek_tlog_quorum_honest_overlap_bridge (n f q1 q2 overlap : Nat)
    (hn : n = 3 * f + 1)
    (hq1 : 2 * f + 1 ≤ q1)
    (hq2 : 2 * f + 1 ≤ q2)
    (hinc : q1 + q2 ≤ n + overlap) :
    f + 1 ≤ overlap :=
  tlog_witness_quorum_honest_overlap n f q1 q2 overlap hn hq1 hq2 hinc

/-- Pillar 3 (Decentralized): General `3f+1 <= n` quorums `q1, q2 >= n - f` share `>= f+1` witnesses. -/
theorem pcek_tlog_quorum_honest_overlap_general_bridge (n f q1 q2 overlap : Nat)
    (hn : 3 * f + 1 ≤ n)
    (hq1 : n - f ≤ q1)
    (hq2 : n - f ≤ q2)
    (hinc : q1 + q2 ≤ n + overlap) :
    f + 1 ≤ overlap :=
  tlog_witness_quorum_honest_overlap_general n f q1 q2 overlap hn hq1 hq2 hinc

/-- Pillar 3 (Decentralized): Passing `tlogQuorumAdmit` certifies monotonic tree, BFT quorum & RFC 6962 separation. -/
theorem pcek_tlog_quorum_admit_sound_bridge (t : TLogQuorumState)
    (payload leftHash rightHash : List Nat)
    (h : tlogQuorumAdmit t = true) :
    t.oldTreeSize ≤ t.newTreeSize ∧
    0 < t.newTreeSize ∧
    t.leafIndex < t.newTreeSize ∧
    3 * t.maxByzantine + 1 ≤ t.totalWitnesses ∧
    2 * t.maxByzantine + 1 ≤ t.signedDistinctWitnesses ∧
    t.signedDistinctWitnesses ≤ t.totalWitnesses ∧
    t.duplicateWitnessCount = 0 ∧
    t.consistencyProofValid = true ∧
    t.inclusionProofValid = true ∧
    t.merkleLeafTag = merkleLeafPrefix ∧
    t.merkleInnerTag = merkleInnerPrefix ∧
    merkleLeafPreimage payload ≠ merkleInnerPreimage leftHash rightHash ∧
    t.allSigsValid = true :=
  tlogQuorumAdmit_sound t payload leftHash rightHash h

/-- Pillar 3 negative bound: duplicate witness signatures (`0 < duplicateWitnessCount`) fail closed. -/
theorem pcek_tlog_rejects_duplicate_witness_bridge (t : TLogQuorumState)
    (h : 0 < t.duplicateWitnessCount) :
    tlogQuorumAdmit t = false :=
  tlog_rejects_duplicate_witness t h

/-- Pillar 3 negative bound: stale tree rollback (`newTreeSize < oldTreeSize`) fails closed. -/
theorem pcek_tlog_rejects_stale_rollback_bridge (t : TLogQuorumState)
    (h : t.newTreeSize < t.oldTreeSize) :
    tlogQuorumAdmit t = false :=
  tlog_rejects_stale_rollback t h

/-- Pillar 4 (Learning): Exact integer FSRS stability is non-decreasing, capped at `365,000` bps,
    and satisfies desirable-difficulty monotonicity (`r1 <= r2 <= 10000 -> S(r2) <= S(r1)`). -/
theorem pcek_fsrs_next_stability_mono_and_capped_bridge (s r1 r2 g : Nat)
    (hs : s ≤ fsrsMaxStabilityBps) (h12 : r1 ≤ r2) (h2 : r2 ≤ 10000) :
    s ≤ fsrsNextStabilityBps s r1 g ∧
    fsrsNextStabilityBps s r1 g ≤ fsrsMaxStabilityBps ∧
    fsrsNextStabilityBps s r2 g ≤ fsrsNextStabilityBps s r1 g :=
  ⟨fsrsNextStabilityBps_ge s r1 g hs,
   fsrsNextStabilityBps_le_max s r1 g,
   fsrsNextStabilityBps_desirable_difficulty s r1 r2 g h12 h2⟩

/-- Pillar 4 (Learning): Exact integer FSRS post-lapse stability stays inside `[100, stabBps]`. -/
theorem pcek_fsrs_lapse_bounds_bridge (stabBps retainBps : Nat)
    (hmin : fsrsMinStabilityBps ≤ stabBps) (hret : retainBps ≤ 10000) :
    fsrsMinStabilityBps ≤ fsrsLapseStabilityBps stabBps retainBps ∧
    fsrsLapseStabilityBps stabBps retainBps ≤ stabBps :=
  fsrsLapseStabilityBps_bounds stabBps retainBps hmin hret

/-- Pillar 4 (Learning): Passing `learningMasteryAdmit` certifies outer-fringe prerequisites & exact FSRS update. -/
theorem pcek_learning_mastery_admit_sound_bridge (l : LearningMasteryState)
    (h : learningMasteryAdmit l = true) :
    andNotBits 16 l.prereqMask l.masteredMask = 0 ∧
    0 < l.targetBit ∧
    andBits 16 l.targetBit l.masteredMask = 0 ∧
    fsrsMinStabilityBps ≤ l.stabBeforeBps ∧
    l.stabBeforeBps ≤ fsrsMaxStabilityBps ∧
    l.retBps ≤ 10000 ∧
    l.recalled = true ∧
    l.stabAfterBps = fsrsNextStabilityBps l.stabBeforeBps l.retBps l.gainBps ∧
    l.stabBeforeBps ≤ l.stabAfterBps ∧
    l.stabAfterBps ≤ fsrsMaxStabilityBps :=
  learningMasteryAdmit_sound l h

/-- Pillar 4 negative bound: any missing prerequisite bit blocks `learningMasteryAdmit`. -/
theorem pcek_learning_rejects_missing_prereq_bridge (l : LearningMasteryState)
    (h : 0 < andNotBits 16 l.prereqMask l.masteredMask) :
    learningMasteryAdmit l = false :=
  learningMastery_rejects_missing_prereq l h

/-- Pillar 5 (Teaching): Passing `teachingGateAdmit` certifies Counterexample-Before-Proof, zero leak & ZPD band. -/
theorem pcek_teaching_gate_admit_sound_bridge (t : TeachingGateState)
    (h : teachingGateAdmit t = true) :
    t.counterexampleTriggered = true ∧
    0 < t.counterexampleWitnessHash ∧
    t.counterexampleRound < t.proofCreditRound ∧
    t.solutionLeaked = false ∧
    t.hintTier ≤ t.maxHintTier ∧
    t.zpdMinBps ≤ t.learnerRateBps ∧
    t.learnerRateBps ≤ t.zpdMaxBps ∧
    t.zpdMaxBps ≤ 10000 :=
  teachingGateAdmit_sound t h

/-- Pillar 5 (Teaching): Counterexample-Before-Proof unlock invariants — skipping counterexample,
    ordering proof before counterexample, or leaking solution unconditionally zeroes credit, while
    valid credit is always capped by `t.maxCredit`. -/
theorem pcek_teaching_counterexample_before_proof_unlock_bridge (t : TeachingGateState) :
    (t.counterexampleTriggered = false → teachingGateAdmit t = false ∧ pcekTeachingCredit t = 0) ∧
    (t.proofCreditRound ≤ t.counterexampleRound → teachingGateAdmit t = false ∧ pcekTeachingCredit t = 0) ∧
    (t.solutionLeaked = true → teachingGateAdmit t = false ∧ pcekTeachingCredit t = 0) ∧
    pcekTeachingCredit t ≤ t.maxCredit :=
  ⟨teachingGate_rejects_untriggered_counterexample t,
   teachingGate_rejects_proof_before_counterexample t,
   teachingGate_rejects_solution_leak t,
   pcekTeachingCredit_le_max t⟩

/-- Pillar 6 (Open Source): Passing `ossPalomar7Admit` certifies 5/5 core kernels, 0 K6 smuggles,
    0 K7 init/trust-critical hits, Dual-TCB `<= 5%`, 100% mutant kill, and 0 external deps. -/
theorem pcek_oss_palomar7_admit_sound_bridge (o : OssPalomar7State)
    (h : ossPalomar7Admit o = true) :
    o.k1To5Passed = 5 ∧
    o.k6SmuggledCount = 0 ∧
    o.k7InitHits = 0 ∧
    o.k7TrustCriticalViolations = 0 ∧
    o.dualTcbBps ≤ 500 ∧
    0 < o.mutantsTotal ∧
    o.mutantsCaught = o.mutantsTotal ∧
    o.externalDeps = 0 :=
  ossPalomar7Admit_sound o h

/-- Project-Level Mastery Coupling: Jointly admitting `pcekBundleAdmit b` and ProofDojo's
    `awardMastery` certifies `ProofDojo.Spec.MasteryGateSpec` alongside all 6 Pillar-53 invariants
    (OS sealing/caps, Ed25519 domain receipt, C2SP TLog quorum, FSRS mastery, Counterexample-Before-Proof,
    and Palomar 7/7 OSS release hygiene). -/
theorem pcek_bundle_pedagogy_mastery_coupled_sound_bridge
    (b : PcekBundle) (payload leftHash rightHash : List Nat)
    (proofOk bugCaught : Bool) (retBps minRetBps : Nat)
    (hPcek : pcekBundleAdmit b = true)
    (hMast : ProofDojo.Pedagogy.awardMastery proofOk bugCaught retBps minRetBps = true) :
    ProofDojo.Spec.MasteryGateSpec proofOk bugCaught retBps minRetBps ∧
    (andBits 4 b.os.seals REQUIRED_SEALS = REQUIRED_SEALS ∧
     andNotBits 8 b.os.requestedCapMask (effectiveCapMask b.os.parentCapMask b.os.childCapMask) = 0 ∧
     b.os.noNewPrivs = true ∧ b.os.seccompEnabled = true) ∧
    (b.crypto.sigLen = 64 ∧ b.crypto.pubKeyLen = 32 ∧
     b.crypto.domainTagOk = true ∧ b.crypto.sCanonical = true ∧
     b.crypto.ed25519Verified = true ∧ b.crypto.digestMatches = true) ∧
    (b.tlog.oldTreeSize ≤ b.tlog.newTreeSize ∧
     3 * b.tlog.maxByzantine + 1 ≤ b.tlog.totalWitnesses ∧
     2 * b.tlog.maxByzantine + 1 ≤ b.tlog.signedDistinctWitnesses ∧
     b.tlog.duplicateWitnessCount = 0 ∧
     merkleLeafPreimage payload ≠ merkleInnerPreimage leftHash rightHash) ∧
    (andNotBits 16 b.learning.prereqMask b.learning.masteredMask = 0 ∧
     b.learning.recalled = true ∧
     b.learning.stabBeforeBps ≤ b.learning.stabAfterBps ∧
     b.learning.stabAfterBps ≤ fsrsMaxStabilityBps) ∧
    (b.teaching.counterexampleTriggered = true ∧
     b.teaching.counterexampleRound < b.teaching.proofCreditRound ∧
     b.teaching.solutionLeaked = false ∧
     pcekTeachingCredit b.teaching ≤ b.teaching.maxCredit) ∧
    (b.oss.k1To5Passed = 5 ∧ b.oss.k6SmuggledCount = 0 ∧
     b.oss.k7InitHits = 0 ∧ b.oss.k7TrustCriticalViolations = 0 ∧
     b.oss.dualTcbBps ≤ 500 ∧ b.oss.mutantsCaught = b.oss.mutantsTotal ∧
     b.oss.externalDeps = 0) :=
  ⟨ProofDojo.Pedagogy.awardMastery_sound proofOk bugCaught retBps minRetBps hMast,
   pcekBundleAdmit_sound b payload leftHash rightHash hPcek⟩

/-- Pillar 53 + Pillar 24 (`TrustedClosure` Kernel #6) Flagship Certified Release Composition. -/
theorem pcek_trusted_release_admit_sound_bridge (b : PcekBundle) (inp : QedLeafInputs)
    (h : pcekTrustedReleaseAdmit b inp = true) :
    pcekBundleAdmit b = true ∧
    1 ≤ inp.targetThms ∧
    inp.checkedThms = inp.targetThms ∧
    inp.missingThms = 0 ∧
    inp.axiomStubs = 0 ∧
    inp.incompleteCount = 0 ∧
    inp.forbiddenAxioms = 0 ∧
    inp.smuggledCount = 0 :=
  pcekTrustedReleaseAdmit_sound b inp h

/-- Concrete Non-Vacuity Witness for Lab 14 (`pcekBundleAdmit = true`, `pcekTeachingCredit = 15`,
    FSRS stability `1200 -> 1849`, 8-word domain-separated SHA-256 digest). -/
theorem nonvac_lab14_pcek_bundle_bridge :
    osSandboxAdmit canonicalPcekBundle.os = true ∧
    cryptoReceiptAdmit canonicalPcekBundle.crypto = true ∧
    tlogQuorumAdmit canonicalPcekBundle.tlog = true ∧
    learningMasteryAdmit canonicalPcekBundle.learning = true ∧
    teachingGateAdmit canonicalPcekBundle.teaching = true ∧
    ossPalomar7Admit canonicalPcekBundle.oss = true ∧
    pcekBundleAdmit canonicalPcekBundle = true ∧
    pcekTeachingCredit canonicalPcekBundle.teaching = 15 ∧
    canonicalPcekBundle.learning.stabAfterBps = 1849 ∧
    (pcekDomainHash [97, 98, 99]).length = 8 ∧
    0 < (pcekDomainHash [97, 98, 99]).length :=
  nonvac_pcek_bundle

/-- Pillar 2 (Ed25519 Curve): Official RFC 8032 base point `B = (ED25519_BX, ED25519_BY)` lies on the curve. -/
theorem pcek_ed25519_basepoint_on_curve_bridge :
    onEd25519Curve ED25519_BX ED25519_BY = true :=
  ed25519_basepoint_on_curve

/-- Pillar 2 (Ed25519 Curve): Twisted Edwards identity point `(0, 1)` lies on the Ed25519 curve. -/
theorem pcek_ed25519_identity_on_curve_bridge :
    onEd25519Curve 0 1 = true :=
  ed25519_identity_on_curve

/-- Pillar 2 (Ed25519 Malleability): Any scalar `s ≥ ED25519_L` unconditionally fails `ed25519StrictAdmit`. -/
theorem pcek_ed25519_strict_admit_rejects_malleable_s_bridge (y s : Nat) (h : ED25519_L ≤ s) :
    ed25519StrictAdmit y s = false :=
  ed25519StrictAdmit_rejects_malleable_s y s h

/-- Pillar 3 (RFC 6962 Merkle): Concrete 2-leaf inclusion verification over executable `CryptoPrim.sha256Bytes`. -/
theorem pcek_rfc6962_merkle_inclusion_verified_bridge :
    let leaf0 : List Nat := [97, 98, 99]
    let leaf1 : List Nat := [100, 101, 102]
    let root := merkleNodeHash (merkleLeafHash leaf0) (merkleLeafHash leaf1)
    verifyMerkleInclusion leaf0 [(false, merkleLeafHash leaf1)] root = true ∧
    verifyMerkleInclusion leaf1 [(true, merkleLeafHash leaf0)] root = true :=
  pcek_rfc6962_merkle_inclusion_verified

/-- Pillar 3 (RFC 6962 Merkle): Flipping 1 byte (`"abc" -> "abd"`) fails executable inclusion verification. -/
theorem pcek_rfc6962_merkle_tamper_rejected_bridge :
    let leaf0 : List Nat := [97, 98, 99]
    let leaf1 : List Nat := [100, 101, 102]
    let root := merkleNodeHash (merkleLeafHash leaf0) (merkleLeafHash leaf1)
    verifyMerkleInclusion [97, 98, 100] [(false, merkleLeafHash leaf1)] root = false :=
  pcek_rfc6962_merkle_tamper_rejected

/-- Pillar 1×2 (Fuel-Bounded 8-Opcode VM): Any successful halt terminates within fuel and yields canonical `u64`. -/
theorem pcek_vm_terminates_within_fuel_bridge (prog : List PcekOp) (fuel val steps : Nat)
    (h : pcekVmExec prog fuel = .ok val steps) :
    steps ≤ fuel ∧ val < 2^64 :=
  pcek_vm_terminates_within_fuel prog fuel val steps h

/-- Pillar 1×2 (VM Canonical Program 1): Evaluates deterministically to `.ok 42 10` under `fuel := 32`. -/
theorem pcek_vm_canonical_prog1_bridge :
    pcekVmExec [.push 7, .push 6, .mul, .push 11, .add, .dup, .xor, .push 42, .add, .halt] 32 =
      .ok 42 10 :=
  pcek_vm_canonical_prog1

/-- Pillar 1×2 (VM Canonical Program 2): Evaluates deterministically to `.ok 184 8` (`(100 - 37) * 3 ^ 5 = 184`). -/
theorem pcek_vm_canonical_prog2_bridge :
    pcekVmExec [.push 100, .push 37, .sub, .push 3, .mul, .push 5, .xor, .halt] 32 =
      .ok 184 8 :=
  pcek_vm_canonical_prog2

/-- Pillar 1×2 (VM Zero-Fuel Bound): Executing any program with `fuel = 0` unconditionally returns `.outOfFuel`. -/
theorem pcek_vm_zero_fuel_out_of_fuel_bridge (prog : List PcekOp) :
    pcekVmExec prog 0 = .outOfFuel :=
  pcek_vm_zero_fuel_out_of_fuel prog

/-- Pillar 1 (OS Triple-Jail): `osTripleJailAdmit` guarantees `0xF` sealing, cap attenuation, NNP, seccomp, Landlock, and RO code `mmap`. -/
theorem pcek_os_triple_jail_sound_bridge (s : OsTripleJailState) (h : osTripleJailAdmit s = true) :
    andBits 4 s.base.seals REQUIRED_SEALS = REQUIRED_SEALS ∧
    andNotBits 8 s.base.requestedCapMask (effectiveCapMask s.base.parentCapMask s.base.childCapMask) = 0 ∧
    andNotBits 8 (effectiveCapMask s.base.parentCapMask s.base.childCapMask) s.base.parentCapMask = 0 ∧
    andNotBits 8 (effectiveCapMask s.base.parentCapMask s.base.childCapMask) s.base.childCapMask = 0 ∧
    s.base.noNewPrivs = true ∧
    s.base.seccompEnabled = true ∧
    s.base.deniedSyscallsBlocked = true ∧
    s.base.sealedWriteDenied = true ∧
    s.landlockFsRestricted = true ∧
    s.sealedCodeMmapReadOnly = true :=
  pcek_os_triple_jail_sound s h

/-- Pillar 6 (OSS Palomar 8/8): `ossPalomar8Admit` certifies Palomar 7/7 invariants plus `k8RefutoVacuityCount = 0`. -/
theorem pcek_oss_palomar8_admit_sound_bridge (o : OssPalomar8State) (h : ossPalomar8Admit o = true) :
    o.base.k1To5Passed = 5 ∧
    o.base.k6SmuggledCount = 0 ∧
    o.base.k7InitHits = 0 ∧
    o.base.k7TrustCriticalViolations = 0 ∧
    o.base.dualTcbBps ≤ 500 ∧
    0 < o.base.mutantsTotal ∧
    o.base.mutantsCaught = o.base.mutantsTotal ∧
    o.base.externalDeps = 0 ∧
    o.k8RefutoVacuityCount = 0 :=
  ossPalomar8Admit_sound o h

/-- Master Six-Pillar Soundness (Palomar 8/8): `pcekMasterAdmit` jointly certifies OS Triple-Jail,
    strict RFC 8032 Ed25519 + curve, BFT C2SP TLog, FSRS mastery, Counterexample-Before-Proof ZPD,
    Palomar 8/8 (`k8 = 0`), and deterministic fuel-bounded bytecode VM termination. -/
theorem pcek_six_pillar_master_sound_bridge (m : PcekMasterState) (payload leftHash rightHash : List Nat)
    (h : pcekMasterAdmit m = true) :
    (andBits 4 m.os.base.seals REQUIRED_SEALS = REQUIRED_SEALS ∧
     andNotBits 8 m.os.base.requestedCapMask
       (effectiveCapMask m.os.base.parentCapMask m.os.base.childCapMask) = 0 ∧
     m.os.base.noNewPrivs = true ∧ m.os.base.seccompEnabled = true ∧
     m.os.landlockFsRestricted = true ∧ m.os.sealedCodeMmapReadOnly = true) ∧
    (m.crypto.sigLen = 64 ∧ m.crypto.pubKeyLen = 32 ∧
     m.crypto.domainTagOk = true ∧ m.crypto.sCanonical = true ∧
     m.crypto.ed25519Verified = true ∧ m.crypto.digestMatches = true ∧
     m.edY < P25519 ∧ m.edS < ED25519_L ∧ onEd25519Curve m.curveX m.curveY = true) ∧
    (m.tlog.oldTreeSize ≤ m.tlog.newTreeSize ∧
     3 * m.tlog.maxByzantine + 1 ≤ m.tlog.totalWitnesses ∧
     2 * m.tlog.maxByzantine + 1 ≤ m.tlog.signedDistinctWitnesses ∧
     m.tlog.duplicateWitnessCount = 0 ∧
     merkleLeafPreimage payload ≠ merkleInnerPreimage leftHash rightHash) ∧
    (andNotBits 16 m.learning.prereqMask m.learning.masteredMask = 0 ∧
     m.learning.recalled = true ∧
     m.learning.stabBeforeBps ≤ m.learning.stabAfterBps ∧
     m.learning.stabAfterBps ≤ fsrsMaxStabilityBps) ∧
    (m.teaching.counterexampleTriggered = true ∧
     m.teaching.counterexampleRound < m.teaching.proofCreditRound ∧
     m.teaching.solutionLeaked = false ∧
     pcekTeachingCredit m.teaching ≤ m.teaching.maxCredit) ∧
    (m.oss.base.k1To5Passed = 5 ∧ m.oss.base.k6SmuggledCount = 0 ∧
     m.oss.base.k7InitHits = 0 ∧ m.oss.base.k7TrustCriticalViolations = 0 ∧
     m.oss.base.dualTcbBps ≤ 500 ∧ m.oss.base.mutantsCaught = m.oss.base.mutantsTotal ∧
     m.oss.base.externalDeps = 0 ∧ m.oss.k8RefutoVacuityCount = 0) ∧
    (∃ steps, pcekVmExec m.vmProg m.vmFuel = .ok m.vmExpectedVal steps ∧
     steps ≤ m.vmFuel ∧ m.vmExpectedVal < 2^64) :=
  pcek_six_pillar_master_sound m payload leftHash rightHash h

/-- Concrete Non-Vacuity Witness (Palomar 8/8): `canonicalPcekMaster` inhabits OS Triple-Jail,
    Ed25519 base point `B` + strict scalar, Palomar 8/8 (`k8 = 0`), and VM execution (`42`, `10` steps). -/
theorem pcek_nonvacuous_canonical_bridge :
    pcekMasterAdmit canonicalPcekMaster = true ∧
    osTripleJailAdmit canonicalPcekMaster.os = true ∧
    ed25519StrictAdmit canonicalPcekMaster.edY canonicalPcekMaster.edS = true ∧
    onEd25519Curve canonicalPcekMaster.curveX canonicalPcekMaster.curveY = true ∧
    ossPalomar8Admit canonicalPcekMaster.oss = true ∧
    pcekVmExec canonicalPcekMaster.vmProg canonicalPcekMaster.vmFuel = .ok 42 10 :=
  pcek_nonvacuous_canonical

end ProofDojo.Labs.ProofCarryingExecKernel
