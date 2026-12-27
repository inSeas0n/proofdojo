/- Negative control 01: MUST FAIL — cannot award mastery without verified kernel proof. -/
import ProofDojo

theorem neg_01_pedagogy_bypass_prereq :
    ProofDojo.Pedagogy.awardMastery false true 9900 8500 = true := rfl
