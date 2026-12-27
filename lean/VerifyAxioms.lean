/-
  VerifyAxioms.lean — Axiom-Ceiling Audit for ProofDojo v0.2.0 (strictly <= {propext})
  Zero Mathlib, Zero Classical.choice, Zero Quot.sound, Zero sorryAx, Zero native_decide.
-/
import ProofDojo

-- Pedagogy & ZPD Kernel (8 theorems)
#print axioms ProofDojo.Pedagogy.awardMastery_sound
#print axioms ProofDojo.Pedagogy.awardMastery_complete
#print axioms ProofDojo.Pedagogy.inZpdFrontier_unmastered
#print axioms ProofDojo.Pedagogy.listAll_mem_true
#print axioms ProofDojo.Pedagogy.inZpdFrontier_prereqs_ok
#print axioms ProofDojo.Pedagogy.dagRank_no_two_cycle
#print axioms ProofDojo.Pedagogy.dagRank_no_three_cycle
#print axioms ProofDojo.Pedagogy.awardMastery_floor_monotone

-- Lab 1: OS Landlock LSM (6 theorems)
#print axioms ProofDojo.Labs.OsLandlock.maskSubset_sound
#print axioms ProofDojo.Labs.OsLandlock.restrictSelf_no_escalation
#print axioms ProofDojo.Labs.OsLandlock.applyRules_no_escalation
#print axioms ProofDojo.Labs.OsLandlock.abiMaskSanitize_bounded
#print axioms ProofDojo.Labs.OsLandlock.renameAllowed_no_escalation
#print axioms ProofDojo.Labs.OsLandlock.landlockTransitionSafe_sound

-- Lab 2: Crypto RFC 9591 FROST (4 theorems)
#print axioms ProofDojo.Labs.CryptoFrost.consumeNonce_requires_fresh
#print axioms ProofDojo.Labs.CryptoFrost.findInvalidSigner_none_all_valid
#print axioms ProofDojo.Labs.CryptoFrost.findInvalidSigner_some_is_invalid
#print axioms ProofDojo.Labs.CryptoFrost.frostAggregateSafe_sound

-- Lab 3: Decentralized RFC 9420 MLS TreeKEM (3 theorems)
#print axioms ProofDojo.Labs.DecentMls.ratchetTreeNodes_pos
#print axioms ProofDojo.Labs.DecentMls.mlsCommitSafe_sound
#print axioms ProofDojo.Labs.DecentMls.mlsCommitSafe_epoch_strict_gt

-- Lab 4: OS Linux eBPF ALU32 Verifier (9 theorems)
#print axioms ProofDojo.Labs.OsEbpfAlu32.u32ToS32_nonneg_of_lt_signBit
#print axioms ProofDojo.Labs.OsEbpfAlu32.u32ToS32_neg_of_ge_signBit
#print axioms ProofDojo.Labs.OsEbpfAlu32.lt_signBit_of_u32ToS32_nonneg
#print axioms ProofDojo.Labs.OsEbpfAlu32.refineSignedNonNeg_sound
#print axioms ProofDojo.Labs.OsEbpfAlu32.alu32AddWrap_no_wrap
#print axioms ProofDojo.Labs.OsEbpfAlu32.ebpfAlu32AccessSafe_sound
#print axioms ProofDojo.Labs.OsEbpfAlu32.ebpfAlu32AccessSafe_concrete_in_bounds
#print axioms ProofDojo.Labs.OsEbpfAlu32.ebpf_alu32_sign_confusion_counterexample
#print axioms ProofDojo.Labs.OsEbpfAlu32.ebpf_alu32_sign_confusion_disproof

-- Lab 5: Decentralized BFT 3f+1 Quorum Intersection (11 theorems)
#print axioms ProofDojo.Labs.DecentBftQuorum.quorum_overlap_inclusion_exclusion
#print axioms ProofDojo.Labs.DecentBftQuorum.overlap_le_byz_add_honest_overlap
#print axioms ProofDojo.Labs.DecentBftQuorum.countPred_pos_implies_exists
#print axioms ProofDojo.Labs.DecentBftQuorum.bft_honest_overlap_pos
#print axioms ProofDojo.Labs.DecentBftQuorum.bft_exists_honest_intersection
#print axioms ProofDojo.Labs.DecentBftQuorum.bft_no_equivocation
#print axioms ProofDojo.Labs.DecentBftQuorum.bft_classic_quorum_safe
#print axioms ProofDojo.Labs.DecentBftQuorum.bftQuorumSafe_sound
#print axioms ProofDojo.Labs.DecentBftQuorum.bft_subquorum_2f_splitbrain_minimal
#print axioms ProofDojo.Labs.DecentBftQuorum.bft_subquorum_2f_splitbrain_parametric
#print axioms ProofDojo.Labs.DecentBftQuorum.bft_subquorum_buggy_disproof

-- BugInjection H1-H5 Disproofs & Non-Vacuity Separations (20 theorems)
#print axioms ProofDojo.BugInjection.h1_landlock_clean_safe
#print axioms ProofDojo.BugInjection.h1_landlock_buggy_escalates
#print axioms ProofDojo.BugInjection.h1_landlock_disproof
#print axioms ProofDojo.BugInjection.h1_landlock_nonvacuous
#print axioms ProofDojo.BugInjection.h2_frost_clean_rejects
#print axioms ProofDojo.BugInjection.h2_frost_buggy_accepts_exploit
#print axioms ProofDojo.BugInjection.h2_frost_disproof
#print axioms ProofDojo.BugInjection.h2_frost_nonvacuous
#print axioms ProofDojo.BugInjection.h3_mls_clean_rejects
#print axioms ProofDojo.BugInjection.h3_mls_buggy_accepts_exploit
#print axioms ProofDojo.BugInjection.h3_mls_disproof
#print axioms ProofDojo.BugInjection.h3_mls_nonvacuous
#print axioms ProofDojo.BugInjection.h4_ebpf_clean_rejects
#print axioms ProofDojo.BugInjection.h4_ebpf_buggy_accepts_exploit
#print axioms ProofDojo.BugInjection.h4_ebpf_disproof
#print axioms ProofDojo.BugInjection.h4_ebpf_nonvacuous
#print axioms ProofDojo.BugInjection.h5_bft_clean_rejects
#print axioms ProofDojo.BugInjection.h5_bft_buggy_accepts_exploit
#print axioms ProofDojo.BugInjection.h5_bft_disproof
#print axioms ProofDojo.BugInjection.h5_bft_nonvacuous

-- Constructive Non-Vacuity Inhabitants (ESC-05 cure, 8 theorems)
#print axioms ProofDojo.NonVacuity.nonvac_pedagogy_mastery
#print axioms ProofDojo.NonVacuity.nonvac_pedagogy_zpd_ready
#print axioms ProofDojo.NonVacuity.nonvac_os_landlock_transition
#print axioms ProofDojo.NonVacuity.nonvac_crypto_frost_aggregate
#print axioms ProofDojo.NonVacuity.nonvac_decent_mls_commit
#print axioms ProofDojo.NonVacuity.nonvac_os_ebpf_alu32_safe
#print axioms ProofDojo.NonVacuity.nonvac_decent_bft_quorum_safe
#print axioms ProofDojo.NonVacuity.proofdojo_nonvacuity_witness_all
