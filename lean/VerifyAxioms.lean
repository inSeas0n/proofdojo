/-
  VerifyAxioms.lean — Axiom-Ceiling Audit for ProofDojo v0.4.0 (strictly <= {propext})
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

-- Lab 6: GAR (arXiv:2510.11769) & Reflected Fenchel-Young Calibration (arXiv:2612.30058) (22 theorems)
#print axioms ProofDojo.GarReflectedFy.gar_zero_credit_without_kernel_accept
#print axioms ProofDojo.GarReflectedFy.gar_sorry_detected_zero_credit
#print axioms ProofDojo.GarReflectedFy.gar_reward_clamped_in_band
#print axioms ProofDojo.GarReflectedFy.gar_fusion_difficulty_monotone_and_bounded
#print axioms ProofDojo.GarReflectedFy.gar_zero_sum_band_conservation
#print axioms ProofDojo.GarReflectedFy.gar_multi_round_budget_conservation
#print axioms ProofDojo.GarReflectedFy.reflected_fy_three_gap_identity_and_nonneg
#print axioms ProofDojo.GarReflectedFy.reflected_fy_score_dominates_each_gap
#print axioms ProofDojo.GarReflectedFy.reflected_fy_spo_plus_symmetric_lambda2
#print axioms ProofDojo.GarReflectedFy.reflected_fy_cures_naive_self_centering_witness
#print axioms ProofDojo.GarReflectedFy.reflected_fy_universal_refinement_bound
#print axioms ProofDojo.GarReflectedFy.split_conformal_finite_sample_coverage_bound
#print axioms ProofDojo.GarReflectedFy.split_conformal_monotone_in_k
#print axioms ProofDojo.GarReflectedFy.split_conformal_rejects_excess_tail
#print axioms ProofDojo.GarReflectedFy.nonvac_gar_admissible_round
#print axioms ProofDojo.GarReflectedFy.nonvac_gar_fused_task
#print axioms ProofDojo.GarReflectedFy.nonvac_reflected_fy_instance
#print axioms ProofDojo.GarReflectedFy.nonvac_split_conformal_calibrated
#print axioms ProofDojo.GarReflectedFy.disproof_m01_gar_credit_on_sorry
#print axioms ProofDojo.GarReflectedFy.disproof_m02_gar_unclamped_reward
#print axioms ProofDojo.GarReflectedFy.disproof_m03_rfy_dropped_reflection
#print axioms ProofDojo.GarReflectedFy.disproof_m04_split_conformal_weakened_denom

-- Lab 7 (VeriEpoch OS): Confidential Realm Attestation + WASI Capability Attenuation (10 theorems)
#print axioms ProofDojo.Labs.OsRealmWasi.andBits_comm
#print axioms ProofDojo.Labs.OsRealmWasi.andBits_assoc
#print axioms ProofDojo.Labs.OsRealmWasi.andBits_absorb_left
#print axioms ProofDojo.Labs.OsRealmWasi.andNotBits_of_andBits_zero
#print axioms ProofDojo.Labs.OsRealmWasi.wasiCapAttenuate_subset_parent
#print axioms ProofDojo.Labs.OsRealmWasi.wasiCapAttenuate_transitive_subset
#print axioms ProofDojo.Labs.OsRealmWasi.realmWasi_admit_implies_isolation
#print axioms ProofDojo.Labs.OsRealmWasi.realmWasi_rejects_debug_enabled
#print axioms ProofDojo.Labs.OsRealmWasi.realmWasi_rejects_host_alias
#print axioms ProofDojo.Labs.OsRealmWasi.realmWasi_rejects_ambient_fd

-- Lab 8 (VeriEpoch Crypto/Decentralized): C2SP Witness Quorum + EIP-7594 PeerDAS (10 theorems)
#print axioms ProofDojo.Labs.DecentC2spPeerDas.pow2Nat_pos
#print axioms ProofDojo.Labs.DecentC2spPeerDas.pow2Nat_mono
#print axioms ProofDojo.Labs.DecentC2spPeerDas.c2sp_quorum_intersection_honest_witness
#print axioms ProofDojo.Labs.DecentC2spPeerDas.c2sp_admit_implies_anti_split_view_and_das
#print axioms ProofDojo.Labs.DecentC2spPeerDas.c2sp_admit_quorum_overlap_honest
#print axioms ProofDojo.Labs.DecentC2spPeerDas.peerdas_soundness_monotone_in_samples
#print axioms ProofDojo.Labs.DecentC2spPeerDas.peerdas_sixteen_samples_bound
#print axioms ProofDojo.Labs.DecentC2spPeerDas.c2sp_rejects_domain_prefix_collision
#print axioms ProofDojo.Labs.DecentC2spPeerDas.c2sp_rejects_underquorum
#print axioms ProofDojo.Labs.DecentC2spPeerDas.c2sp_rejects_tree_rollback

-- Lab 9 (VeriEpoch Learning/Teaching): Anytime-Valid e-Process RLVR + Q-Matrix ZPD (11 theorems)
#print axioms ProofDojo.Labs.LearningRlvrZpd.rlvr_unkilled_mutant_forces_zero_wealth
#print axioms ProofDojo.Labs.LearningRlvrZpd.rlvr_unclean_kernel6_forces_zero_wealth
#print axioms ProofDojo.Labs.LearningRlvrZpd.rlvr_null_supermartingale_bounded_by_scale
#print axioms ProofDojo.Labs.LearningRlvrZpd.rlvr_null_supermartingale_never_promotes
#print axioms ProofDojo.Labs.LearningRlvrZpd.rlvr_admit_implies_verified_threshold
#print axioms ProofDojo.Labs.LearningRlvrZpd.teaching_admit_implies_prereq_and_zpd
#print axioms ProofDojo.Labs.LearningRlvrZpd.teaching_diagnostic_blame_blocks_admit
#print axioms ProofDojo.Labs.LearningRlvrZpd.teaching_rejects_answer_leak
#print axioms ProofDojo.Labs.LearningRlvrZpd.teaching_rasch_margin_monotone
#print axioms ProofDojo.Labs.LearningRlvrZpd.teaching_rejects_out_of_zpd_hard
#print axioms ProofDojo.Labs.LearningRlvrZpd.rlvrZpd_mastery_admit_sound

-- Lab 10 (Wave 92 CertKernelMPC): seL4 CDT + memfd_seal 0xF + F_{M_61} SPDZ + FormalEcon VCG (29 theorems)
#print axioms ProofDojo.Labs.CertMpcCdt.cdtMint_non_amplifying
#print axioms ProofDojo.Labs.CertMpcCdt.cdtMint_transitive_non_amplifying
#print axioms ProofDojo.Labs.CertMpcCdt.cdtRevoke_preserves_length
#print axioms ProofDojo.Labs.CertMpcCdt.cdtRevoke_zero_dangling
#print axioms ProofDojo.Labs.CertMpcCdt.memfdSealsComplete_blocks_write
#print axioms ProofDojo.Labs.CertMpcCdt.memfdSealsComplete_blocks_resize
#print axioms ProofDojo.Labs.CertMpcCdt.memfdSealsComplete_blocks_reseal
#print axioms ProofDojo.Labs.CertMpcCdt.memfdCodePageAdmit_implies_immutable
#print axioms ProofDojo.Labs.CertMpcCdt.memfdCodePageAdmit_rejects_unsealed
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcOsAdmit_sound
#print axioms ProofDojo.Labs.CertMpcCdt.m61_eq_pow61_sub1
#print axioms ProofDojo.Labs.CertMpcCdt.beaver_triple_mod_sound
#print axioms ProofDojo.Labs.CertMpcCdt.beaver_triple_m61_sound
#print axioms ProofDojo.Labs.CertMpcCdt.spdz_mac_forgery_nonzero
#print axioms ProofDojo.Labs.CertMpcCdt.spdz_mac_m61_forgery_nonzero
#print axioms ProofDojo.Labs.CertMpcCdt.spdz_mac_forgery_detected
#print axioms ProofDojo.Labs.CertMpcCdt.spdz_mac_honest_accepts
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcCryptoAdmit_sound
#print axioms ProofDojo.Labs.CertMpcCdt.vcg_clarke_pivot_dsic
#print axioms ProofDojo.Labs.CertMpcCdt.vcg_clarke_pivot_ir
#print axioms ProofDojo.Labs.CertMpcCdt.vcg_payment_bounded_by_bid
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcVcgAdmit_sound
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcCdtAdmit_sound
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcOsAdmit_rejects_unsealed
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcOsAdmit_rejects_no_allow_seal
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcCryptoAdmit_rejects_forged_mac
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcVcgAdmit_rejects_inverted_ext
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcCdtAdmit_rejects_unsealed
#print axioms ProofDojo.Labs.CertMpcCdt.certMpcCdtAdmit_rejects_forged_mac

-- BugInjection H1-H10 Disproofs & Non-Vacuity Separations (40 theorems)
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
#print axioms ProofDojo.BugInjection.h6_realm_clean_rejects
#print axioms ProofDojo.BugInjection.h6_realm_buggy_accepts_exploit
#print axioms ProofDojo.BugInjection.h6_realm_disproof
#print axioms ProofDojo.BugInjection.h6_realm_nonvacuous
#print axioms ProofDojo.BugInjection.h7_c2sp_clean_rejects
#print axioms ProofDojo.BugInjection.h7_c2sp_buggy_accepts_exploit
#print axioms ProofDojo.BugInjection.h7_c2sp_disproof
#print axioms ProofDojo.BugInjection.h7_c2sp_nonvacuous
#print axioms ProofDojo.BugInjection.h8_rlvr_clean_rejects
#print axioms ProofDojo.BugInjection.h8_rlvr_buggy_accepts_exploit
#print axioms ProofDojo.BugInjection.h8_rlvr_disproof
#print axioms ProofDojo.BugInjection.h8_rlvr_nonvacuous
#print axioms ProofDojo.BugInjection.h9_cert_mpc_os_clean_rejects
#print axioms ProofDojo.BugInjection.h9_cert_mpc_os_buggy_accepts_exploit
#print axioms ProofDojo.BugInjection.h9_cert_mpc_os_disproof
#print axioms ProofDojo.BugInjection.h9_cert_mpc_os_nonvacuous
#print axioms ProofDojo.BugInjection.h10_cert_mpc_spdz_clean_rejects
#print axioms ProofDojo.BugInjection.h10_cert_mpc_spdz_buggy_accepts_exploit
#print axioms ProofDojo.BugInjection.h10_cert_mpc_spdz_disproof
#print axioms ProofDojo.BugInjection.h10_cert_mpc_spdz_nonvacuous

-- Constructive Non-Vacuity Inhabitants (ESC-05 cure, 12 theorems)
#print axioms ProofDojo.NonVacuity.nonvac_pedagogy_mastery
#print axioms ProofDojo.NonVacuity.nonvac_pedagogy_zpd_ready
#print axioms ProofDojo.NonVacuity.nonvac_os_landlock_transition
#print axioms ProofDojo.NonVacuity.nonvac_crypto_frost_aggregate
#print axioms ProofDojo.NonVacuity.nonvac_decent_mls_commit
#print axioms ProofDojo.NonVacuity.nonvac_os_ebpf_alu32_safe
#print axioms ProofDojo.NonVacuity.nonvac_decent_bft_quorum_safe
#print axioms ProofDojo.NonVacuity.nonvac_os_realm_wasi
#print axioms ProofDojo.NonVacuity.nonvac_decent_c2sp_peerdas
#print axioms ProofDojo.NonVacuity.nonvac_learning_rlvr_zpd
#print axioms ProofDojo.NonVacuity.nonvac_cert_mpc_cdt
#print axioms ProofDojo.NonVacuity.proofdojo_nonvacuity_witness_all
