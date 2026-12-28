/- Negative control 09 (RLVR e-Process + ZPD): MUST FAIL — unkilled BugInjection mutant cannot promote RLVR policy. -/
import ProofDojo

theorem neg_09_rlvr_unkilled_mutant :
    ProofDojo.Labs.LearningRlvrZpd.rlvrZpdMasteryAdmit
      ⟨true, false, true, 1000000, 20, 10000000, 5000000⟩
      ⟨true, 7, 7, 500, 510, 50, true, true⟩ = true := rfl
