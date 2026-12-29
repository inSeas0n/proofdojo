/- Negative control 13a (Lab 13 RealCodeCve Anti-Peek): MUST FAIL — pre-commit hint peek zeroes mastery and blocks gate. -/
import ProofDojo

theorem neg_13a_cve_peek_before_commit :
    ConstellationCore.RealCodeCvePedagogy.cveAntiPeekOk
      ⟨⟨1, 2, 4242, 4242, 1, true, 15, 20, 4, 7⟩, 0, 2, 2, true⟩ = true := rfl
