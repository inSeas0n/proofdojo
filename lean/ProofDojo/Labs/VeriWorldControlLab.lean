/-
  ProofDojo.Labs.VeriWorldControlLab — Lab 10 (All 6 Core Mission Pillars × Kernel #6):
  Six-Pillar World-Model Control & Trusted-Closure Cross-Canon Synthesis consuming
  vendored `ConstellationCoreSingle.lean v4.0.0` (`ConstellationCore.VeriWorldControl`
  and `ConstellationCore.TrustedClosure`).

  Covers all 6 Core Mission Pillars simultaneously:
    1. OS: Rewrite-Resistant Capability Attenuation & Runtime Rollback
    2. Cryptography: Post-Quantum Post-Compromise Security (PQ-PCS) Chunked ML-KEM Healing
    3. Decentralized Technologies: PQC C2SP TLog & 2f+1 BFT Witness Quorum Intersection
    4. Learning: CLS-RSI Fast-Wake Non-Regression & Slow-Sleep MDL Contraction
    5. Teaching: Lean World-Model Error Diagnosis & Zero-Leakage ZPD Budget
    6. Open Source: Reproducible C3/A Artifact Provenance & Kernel #6 Proof-Body Invariance

  Pure-Init Lean 4.37.0 | 0 Mathlib | 0 Classical.choice | 0 Quot.sound | 0 sorryAx | [] axioms.
  Palomar Kernel #6 Isolation: ZERO `def`/`structure` in this file; every statement references
  only vendored `ConstellationCore.VeriWorldControl`, `ConstellationCore.TrustedClosure`, and `Init`.
-/
import Vendor.ConstellationCoreSingle

namespace ProofDojo.Labs.VeriWorldControl

open ConstellationCore.VeriWorldControl
open ConstellationCore.TrustedClosure

/-- Pillar 1 (OS): Capability attenuation never escalates bits and respects `allowMask`;
    exhausting retries halts side-effect execution; runtime rollback restores clean root. -/
theorem vwc_os_cap_attenuation_and_exhaustion_halt
    (st : OsCapState) (allowMask reqMask i : Nat)
    (hBit : bitAt (bitAnd16 st.capMask allowMask) i = true)
    (hExh : st.maxRetries ≤ st.denials + 1) :
    bitAt st.capMask i = true ∧
    bitAt allowMask i = true ∧
    canExecuteSideEffect (applyCapRewrite st allowMask true) reqMask = false ∧
    (applyRuntimeRollback st).liveRoot = st.cleanRoot ∧
    (applyRuntimeRollback st).dirtyCaps = 0 ∧
    (applyRuntimeRollback st).halted = true :=
  ⟨os_cap_attenuation_no_bit_escalation st.capMask allowMask i hBit,
   os_cap_attenuation_respects_allow_mask st.capMask allowMask i hBit,
   os_rewrite_exhaustion_blocks_side_effect st allowMask reqMask hExh,
   os_rollback_restores_clean_root_and_zeros_dirty st⟩

/-- Pillar 1 (OS): Passing `osSafeAdmit` guarantees non-halted clean root with 0 dirty caps
    and strictly bounded denials, whereas any positive `dirtyCaps` is rejected. -/
theorem vwc_os_safe_admit_sound
    (st : OsCapState) (allowMask reqMask : Nat)
    (h : osSafeAdmit st allowMask reqMask = true) :
    st.halted = false ∧
    0 < st.maxRetries ∧
    st.denials < st.maxRetries ∧
    0 < st.cleanRoot ∧
    st.liveRoot = st.cleanRoot ∧
    st.dirtyCaps = 0 :=
  os_safe_admit_sound st allowMask reqMask h

/-- Pillar 2 (Cryptography): Even after quantum DH compromise and stolen prior state,
    a valid chunked ML-KEM ratchet transition heals `advKnowsKey = false`, clears
    `priorStateStolen = false`, and advances the epoch by `+1`. -/
theorem vwc_crypto_pq_pcs_heals_quantum_compromise
    (st : PqPcsState) (msgEpoch : Nat)
    (hQuantum : st.dhCompromisedByQuantum = true)
    (hStolen : st.priorStateStolen = true)
    (hAdvKnows : st.advKnowsKey = true)
    (hAdmit : pqPcsTransitionAdmit st msgEpoch = true) :
    (advanceChunkedKemRatchet st msgEpoch).advKnowsKey = false ∧
    (advanceChunkedKemRatchet st msgEpoch).priorStateStolen = false ∧
    (advanceChunkedKemRatchet st msgEpoch).epoch = st.epoch + 1 :=
  pq_pcs_heals_after_quantum_compromise st msgEpoch hQuantum hStolen hAdvKnows hAdmit

/-- Pillar 2 (Cryptography): Incomplete ML-KEM chunks, epoch replay, or unzeroized key slots
    unconditionally fail closed and leave the ratchet state unchanged. -/
theorem vwc_crypto_pq_pcs_rejects_incomplete_or_replay
    (st : PqPcsState) (msgEpoch : Nat)
    (hBad : st.chunksReceived < st.chunksTotal ∨ msgEpoch ≤ st.epoch ∨ st.oldSlotZeroized = false) :
    pqPcsTransitionAdmit st msgEpoch = false ∧
    advanceChunkedKemRatchet st msgEpoch = st := by
  have hRej : pqPcsTransitionAdmit st msgEpoch = false := by
    cases hBad with
    | inl hInc => exact pq_pcs_incomplete_chunks_rejected st msgEpoch hInc
    | inr hRest =>
      cases hRest with
      | inl hRep => exact pq_pcs_epoch_replay_rejected st msgEpoch hRep
      | inr hUnz => exact pq_pcs_unzeroized_slot_rejected st msgEpoch hUnz
  exact ⟨hRej, pq_pcs_rejected_transition_preserves_state st msgEpoch hRej⟩

/-- Pillar 3 (Decentralized): Two valid PQC C2SP TLog states sharing Byzantine bound `f`
    guarantee `>= 1` honest witness overlap, strict 32-byte digest compression over
    `>= 2420`-byte ML-DSA signatures, and zero duplicate witnesses. -/
theorem vwc_decent_pqc_tlog_quorum_and_compression
    (st1 st2 : PqcTLogState)
    (h1 : pqcTLogAdmit st1 = true)
    (h2 : pqcTLogAdmit st2 = true)
    (hSameF : st1.maxByzantine = st2.maxByzantine) :
    1 ≤ honestQuorumOverlap st1.validatorCount st1.maxByzantine st1.witnessCount st2.witnessCount ∧
    st1.leafDigestBytes < st1.pqcSigBytes ∧
    st1.duplicateWitnesses = 0 ∧
    st1.prefixConsistent = true := by
  have s1 := pqc_tlog_admit_sound st1 h1
  exact ⟨pqc_tlog_two_quorums_share_honest_witness st1 st2 h1 h2 hSameF,
         pqc_tlog_leaf_strictly_compresses_pqc_sig st1 h1,
         s1.2.2.2.2.2.2.2.1,
         s1.2.2.2.2.2.1⟩

/-- Pillar 3 (Decentralized): Any duplicate witness or broken RFC 6962 prefix consistency
    causes `pqcTLogAdmit` to fail closed. -/
theorem vwc_decent_pqc_tlog_rejects_dup_or_equivocation
    (st : PqcTLogState)
    (hBad : 0 < st.duplicateWitnesses ∨ st.prefixConsistent = false) :
    pqcTLogAdmit st = false := by
  cases hBad with
  | inl hDup => exact pqc_tlog_rejects_duplicate_witnesses st hDup
  | inr hNoPref => exact pqc_tlog_rejects_prefix_equivocation st hNoPref

/-- Pillar 4 (Learning): Dual CLS-RSI admission certifies positive net wake gain,
    strict slow-sleep MDL+penalty contraction, and non-regressing positive anchor score. -/
theorem vwc_learning_cls_rsi_dual_mdl_and_anchor
    (st : ClsRsiState)
    (h : clsRsiDualAdmit st = true) :
    st.wakeRegressions < st.wakeFixes ∧
    st.mdlAfter + st.penaltyAfter < st.mdlBefore + st.penaltyBefore ∧
    st.anchorBefore ≤ st.anchorAfter ∧
    0 < st.anchorBefore :=
  cls_rsi_dual_admit_sound st h

/-- Pillar 5 (Teaching): Passing `worldModelTutorAdmit` guarantees strict error reduction,
    exact budget decrement, bounded Socratic hint level (`0 < hintLevel < fullProofLevel`),
    and zero answer leakage (`answerLeaked = false`). -/
theorem vwc_teaching_world_model_zpd_no_leak
    (st : WorldModelTutorState)
    (h : worldModelTutorAdmit st = true) :
    st.errorMeasureAfter + 1 ≤ st.errorMeasureBefore ∧
    stepWorldModelBudget st + 1 = st.stepsRemaining ∧
    0 < st.hintLevel ∧
    st.hintLevel < st.fullProofLevel ∧
    st.answerLeaked = false := by
  have hs := world_model_tutor_admit_sound st h
  have hp := world_model_tutor_strict_progress st h
  exact ⟨hp.1, hp.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

/-- Pillar 6 (Open Source): Passing `ossC3AAdmit` certifies reproducible positive hashes,
    zero `sorry`, zero custom axioms, zero `native_decide`, and a pinned comparator. -/
theorem vwc_oss_c3a_reproducible_zero_sorry
    (art : OssC3AArtifact)
    (h : ossC3AAdmit art = true) :
    0 < art.buildHashA ∧
    art.buildHashA = art.buildHashB ∧
    art.sorryCount = 0 ∧
    art.customAxiomCount = 0 ∧
    art.nativeDecideCount = 0 ∧
    art.comparatorPinned = true :=
  oss_c3a_admit_sound art h

/-- Master Six-Pillar Compositional Synthesis: `veriWorldControlAdmit b = true` simultaneously
    certifies OS, Cryptography, Decentralized, Learning, Teaching, and Open Source invariants. -/
theorem vwc_six_pillar_master_sound
    (b : VeriWorldBundle)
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
  veriWorldControl_six_pillar_sound b h

/-- Cross-Canon Kernel #6 Composition: Composes `veriWorldTrustedClosureAdmit` with zero
    smuggled statement closure to certify all 6 mission pillars plus proof-body invariance. -/
theorem vwc_trusted_closure_kernel6_composition
    (b : VeriWorldBundle)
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
  veriWorld_trustedClosure_composition_sound b inp env roots fuel f hAdmit hClosZero

/-- Six-Pillar Non-Separability & Canonical Witness: `canonicalBundle` is admitted, and
    ablating ANY of the 6 core mission pillars admits a concrete safety breach. -/
theorem vwc_six_pillar_non_separable_and_canonical :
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
  ⟨veriWorldControl_canonical_nonvacuous,
   ablation_drop_os_breaks_safety,
   ablation_drop_crypto_breaks_pq_pcs,
   ablation_drop_decent_breaks_equivocation,
   ablation_drop_learning_breaks_nonregression,
   ablation_drop_teaching_breaks_diagnostic_repair,
   ablation_drop_oss_breaks_c3a_binding⟩

end ProofDojo.Labs.VeriWorldControl
