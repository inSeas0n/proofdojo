/- Negative control 13b (Lab 13 RealCodeCve Zero-Sorry): MUST FAIL — submission with sorryCount > 0 cannot earn mastery. -/
import ProofDojo

theorem neg_13b_cve_sorry_mastery_credit :
    ConstellationCore.RealCodeCvePedagogy.cveAwardedMastery
      ⟨ConstellationCore.RealCodeCvePedagogy.canonicalLab10CommitReveal, 1, 2, 2, true⟩ = 15 := rfl
