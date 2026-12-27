/-
  VerifyAxioms.lean — Axiom-Ceiling Audit for ProofDojo (strictly <= {propext})
  Zero Mathlib, Zero Classical.choice, Zero Quot.sound, Zero sorryAx, Zero native_decide.
-/
import ProofDojo

#print axioms ProofDojo.Pedagogy.awardMastery_sound
#print axioms ProofDojo.Pedagogy.awardMastery_complete
#print axioms ProofDojo.Pedagogy.inZpdFrontier_unmastered
#print axioms ProofDojo.Pedagogy.inZpdFrontier_prereqs_ok
#print axioms ProofDojo.Pedagogy.dagRank_no_two_cycle
#print axioms ProofDojo.Pedagogy.dagRank_no_three_cycle
#print axioms ProofDojo.Pedagogy.awardMastery_floor_monotone
#print axioms ProofDojo.Labs.OsLandlock.maskSubset_sound
#print axioms ProofDojo.Labs.OsLandlock.restrictSelf_no_escalation
#print axioms ProofDojo.Labs.OsLandlock.applyRules_no_escalation
#print axioms ProofDojo.Labs.OsLandlock.abiMaskSanitize_bounded
#print axioms ProofDojo.Labs.OsLandlock.renameAllowed_no_escalation
#print axioms ProofDojo.Labs.OsLandlock.landlockTransitionSafe_sound
#print axioms ProofDojo.Labs.CryptoFrost.consumeNonce_requires_fresh
#print axioms ProofDojo.Labs.CryptoFrost.findInvalidSigner_none_all_valid
#print axioms ProofDojo.Labs.CryptoFrost.findInvalidSigner_some_is_invalid
#print axioms ProofDojo.Labs.CryptoFrost.frostAggregateSafe_sound
#print axioms ProofDojo.Labs.DecentMls.ratchetTreeNodes_pos
#print axioms ProofDojo.Labs.DecentMls.mlsCommitSafe_sound
#print axioms ProofDojo.Labs.DecentMls.mlsCommitSafe_epoch_strict_gt
#print axioms ProofDojo.BugInjection.h1_landlock_disproof
#print axioms ProofDojo.BugInjection.h1_landlock_nonvacuous
#print axioms ProofDojo.BugInjection.h2_frost_disproof
#print axioms ProofDojo.BugInjection.h2_frost_nonvacuous
#print axioms ProofDojo.BugInjection.h3_mls_disproof
#print axioms ProofDojo.BugInjection.h3_mls_nonvacuous
