/-
  VerifyAxioms.lean — Axiom-Ceiling Audit for ProofDojo v1.1.0 (strictly <= {propext})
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

-- Lab 10 (All 6 Mission Pillars × Kernel #6): VeriWorldControl Synthesis (12 theorems)
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_os_cap_attenuation_and_exhaustion_halt
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_os_safe_admit_sound
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_crypto_pq_pcs_heals_quantum_compromise
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_crypto_pq_pcs_rejects_incomplete_or_replay
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_decent_pqc_tlog_quorum_and_compression
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_decent_pqc_tlog_rejects_dup_or_equivocation
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_learning_cls_rsi_dual_mdl_and_anchor
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_teaching_world_model_zpd_no_leak
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_oss_c3a_reproducible_zero_sorry
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_six_pillar_master_sound
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_trusted_closure_kernel6_composition
#print axioms ProofDojo.Labs.VeriWorldControl.vwc_six_pillar_non_separable_and_canonical

-- Lab 11: Decentralized Cooperative Proof-Pool Reciprocity (Engram Seed 1, 16 theorems)
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_solo_dominance_breakeven_bridge
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_beats_solo_iff_bridge
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_single_worker_never_dominates
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_exact_breakeven_killed
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_sybil_two_way_invariance
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_sybil_nway_invariance
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_sybil_pool_conservation
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_receipt_credit_deterministic_sound
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_advisor_non_interference_receipt
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_advisor_non_interference_k7
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_receipt_unverified_zero_credit
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_receipt_unclean_axioms_zero_credit
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_six_pillar_super_convergence_bridge
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_super_convergence_rejects_os_host_write_bridge
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_super_convergence_rejects_unverified_receipt_bridge
#print axioms ProofDojo.Labs.DecentCoopProofPool.coopPool_super_convergence_rejects_k7_or_k6_bridge

-- Lab 12: CertKernelMPC OS seL4 CDT + memfd_seal + F_{M_61} SPDZ + VCG Escrow (18 theorems)
#print axioms ProofDojo.Labs.CertMpcCdt.cdt_mint_non_amplifying_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.cdt_revoke_zero_dangling_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.memfd_seal_immutable_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.memfd_seal_rejects_unsealed_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.retype_split_disjoint_and_conserving_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.m61_lucas_primality_cert_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.spdz_privacy_bijection_m61_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.beaver_triple_m61_sound_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.spdz_mac_forgery_detected_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.spdz_mac_honest_accepts_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.hybrid_combiner_requires_both_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.vcg_clarke_pivot_dsic_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.vcg_clarke_pivot_ir_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.vcg_payment_bounded_by_bid_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.escrow_unique_honest_equilibrium_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.certkernel_mpc_learning_teaching_oss_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.certkernel_mpc_six_pillar_sound_bridge
#print axioms ProofDojo.Labs.CertMpcCdt.certkernel_mpc_fail_closed_disproofs_bridge

-- Lab 13: Real-Code CVE Pedagogy Pillar 52 Anti-Peek + Outer-Fringe + 5 Real-Code Pillars (21 theorems)
#print axioms ProofDojo.Labs.RealCodeCve.cve_anti_peek_commit_before_reveal_sound_bridge
#print axioms ProofDojo.Labs.RealCodeCve.cve_anti_peek_rejects_hint_peek_bridge
#print axioms ProofDojo.Labs.RealCodeCve.cve_anti_peek_rejects_sorry_bridge
#print axioms ProofDojo.Labs.RealCodeCve.cve_anti_peek_rejects_wrong_bug_class_bridge
#print axioms ProofDojo.Labs.RealCodeCve.cve_mastery_zero_without_mutant_kill_bridge
#print axioms ProofDojo.Labs.RealCodeCve.cve_mastery_bounded_by_cap_bridge
#print axioms ProofDojo.Labs.RealCodeCve.conformal_ceil_coverage_ge_target_bridge
#print axioms ProofDojo.Labs.RealCodeCve.outer_fringe_schedule_sound_bridge
#print axioms ProofDojo.Labs.RealCodeCve.outer_fringe_rejects_missing_prereq_bridge
#print axioms ProofDojo.Labs.RealCodeCve.outer_fringe_rejects_already_mastered_bridge
#print axioms ProofDojo.Labs.RealCodeCve.ioUring_cheri_admit_sound_bridge
#print axioms ProofDojo.Labs.RealCodeCve.ioUring_cheri_rejects_bad_tag_bridge
#print axioms ProofDojo.Labs.RealCodeCve.openMls_treekem_admit_sound_bridge
#print axioms ProofDojo.Labs.RealCodeCve.openMls_treekem_rejects_zombie_bridge
#print axioms ProofDojo.Labs.RealCodeCve.cometBft_quorum_merkle_sound_bridge
#print axioms ProofDojo.Labs.RealCodeCve.fsrs_retrievability_mono_sound_bridge
#print axioms ProofDojo.Labs.RealCodeCve.tuf_snapshot_pin_sound_bridge
#print axioms ProofDojo.Labs.RealCodeCve.tuf_snapshot_rejects_rollback_bridge
#print axioms ProofDojo.Labs.RealCodeCve.realCodeCveLab_full_admit_sound_bridge
#print axioms ProofDojo.Labs.RealCodeCve.realCodeCve_trusted_release_sound_bridge
#print axioms ProofDojo.Labs.RealCodeCve.nonvac_lab13_real_code_cve_session_bridge

-- BugInjection H1-H12 Disproofs & Non-Vacuity Separations (48 theorems)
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
#print axioms ProofDojo.BugInjection.h9_vwc_clean_rejects
#print axioms ProofDojo.BugInjection.h9_vwc_buggy_accepts_exploit
#print axioms ProofDojo.BugInjection.h9_vwc_disproof
#print axioms ProofDojo.BugInjection.h9_vwc_nonvacuous
#print axioms ProofDojo.BugInjection.h10_coop_sybil_clean_holds
#print axioms ProofDojo.BugInjection.h10_coop_sybil_buggy_amplifies
#print axioms ProofDojo.BugInjection.h10_coop_sybil_disproof
#print axioms ProofDojo.BugInjection.h10_coop_sybil_nonvacuous
#print axioms ProofDojo.BugInjection.h11_cert_mpc_clean_rejects
#print axioms ProofDojo.BugInjection.h11_cert_mpc_buggy_accepts_exploit
#print axioms ProofDojo.BugInjection.h11_cert_mpc_disproof
#print axioms ProofDojo.BugInjection.h11_cert_mpc_nonvacuous
#print axioms ProofDojo.BugInjection.h12_cve_peek_clean_rejects
#print axioms ProofDojo.BugInjection.h12_cve_peek_buggy_accepts_exploit
#print axioms ProofDojo.BugInjection.h12_cve_peek_disproof
#print axioms ProofDojo.BugInjection.h12_cve_peek_nonvacuous

-- Constructive Non-Vacuity Inhabitants (ESC-05 cure, 15 theorems)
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
#print axioms ProofDojo.NonVacuity.nonvac_veriworld_control
#print axioms ProofDojo.NonVacuity.nonvac_decent_coop_proof_pool
#print axioms ProofDojo.NonVacuity.nonvac_cert_mpc_cdt
#print axioms ProofDojo.NonVacuity.nonvac_real_code_cve_pedagogy
#print axioms ProofDojo.NonVacuity.nonvac_pcek_lab14
#print axioms ProofDojo.NonVacuity.nonvac_pqc_attest_lab15
#print axioms ProofDojo.NonVacuity.proofdojo_nonvacuity_witness_all

-- Lab 14: Proof-Carrying Execution Kernel Pillar 53 (37 theorems)
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_cap_attenuation_non_amplifying_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_sandbox_admit_sound_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_sandbox_rejects_unsealed_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_sandbox_rejects_cap_escalation_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_sandbox_rejects_no_seccomp_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_crypto_domain_preimage_disjoint_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_crypto_receipt_admit_sound_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_crypto_receipt_rejects_malleable_s_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_crypto_receipt_rejects_wrong_domain_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_quorum_honest_overlap_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_quorum_honest_overlap_general_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_quorum_admit_sound_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_rejects_duplicate_witness_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_tlog_rejects_stale_rollback_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_fsrs_next_stability_mono_and_capped_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_fsrs_lapse_bounds_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_learning_mastery_admit_sound_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_learning_rejects_missing_prereq_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_teaching_gate_admit_sound_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_teaching_counterexample_before_proof_unlock_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_oss_palomar7_admit_sound_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_bundle_pedagogy_mastery_coupled_sound_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_trusted_release_admit_sound_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.nonvac_lab14_pcek_bundle_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_ed25519_basepoint_on_curve_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_ed25519_identity_on_curve_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_ed25519_strict_admit_rejects_malleable_s_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_rfc6962_merkle_inclusion_verified_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_rfc6962_merkle_tamper_rejected_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_vm_terminates_within_fuel_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_vm_canonical_prog1_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_vm_canonical_prog2_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_vm_zero_fuel_out_of_fuel_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_os_triple_jail_sound_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_oss_palomar8_admit_sound_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_six_pillar_master_sound_bridge
#print axioms ProofDojo.Labs.ProofCarryingExecKernel.pcek_nonvacuous_canonical_bridge

-- BugInjection H13 Disproofs & 6 Non-Separability Pillar Ablations (10 theorems)
#print axioms ProofDojo.BugInjection.h13_pcek_clean_rejects
#print axioms ProofDojo.BugInjection.h13_pcek_buggy_accepts_exploit
#print axioms ProofDojo.BugInjection.h13_pcek_disproof
#print axioms ProofDojo.BugInjection.h13_pcek_nonvacuous
#print axioms ProofDojo.BugInjection.h13_pcek_ablation_1_os_unsealed
#print axioms ProofDojo.BugInjection.h13_pcek_ablation_2_crypto_malleable
#print axioms ProofDojo.BugInjection.h13_pcek_ablation_3_decent_dup_witness
#print axioms ProofDojo.BugInjection.h13_pcek_ablation_4_learning_missing_prereq
#print axioms ProofDojo.BugInjection.h13_pcek_ablation_5_teaching_skip_counterexample
#print axioms ProofDojo.BugInjection.h13_pcek_ablation_6_oss_k6_smuggle

-- Lab 15: NIST FIPS 203 ML-KEM + Proof-Carrying Attestation Pillar 54 (20 theorems)
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_barrett_compress_exact_all_d_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_decompress_compress_distortion_bound_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_noise_margin_recovery_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_noise_margin_sharp_flip_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_barrett_d10_bias_mutant_witness_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_ek_canonical_iff_lt_3329_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_ek_rejects_noncanonical_witness_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_fo_select_valid_returns_kbar_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_fo_select_tampered_returns_implicit_reject_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_rfc6962_leaf_node_disjoint_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_dsse_pae_distinct_type_len_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_bft_distinct_witness_quorum_overlap_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_attest_admit_sound_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_attest_rejects_kyberslash_div_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_attest_rejects_underquorum_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_attest_rejects_k8_vacuity_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_socratic_peek_forfeits_credit_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_socratic_anti_peek_monotone_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_master_bundle_pedagogy_coupled_sound_bridge
#print axioms ProofDojo.Labs.PqcProofAttest.pqc_master_nonvacuous_canonical_bridge

-- BugInjection H14 Disproofs & 4 Non-Separability Pillar Ablations (8 theorems)
#print axioms ProofDojo.BugInjection.h14_pqc_clean_rejects
#print axioms ProofDojo.BugInjection.h14_pqc_buggy_accepts_exploit
#print axioms ProofDojo.BugInjection.h14_pqc_disproof
#print axioms ProofDojo.BugInjection.h14_pqc_nonvacuous
#print axioms ProofDojo.BugInjection.h14_pqc_ablation_1_kyberslash_div
#print axioms ProofDojo.BugInjection.h14_pqc_ablation_2_noncanon_ek
#print axioms ProofDojo.BugInjection.h14_pqc_ablation_3_bft_underquorum
#print axioms ProofDojo.BugInjection.h14_pqc_ablation_4_socratic_peek
