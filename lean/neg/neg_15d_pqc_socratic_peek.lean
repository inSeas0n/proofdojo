/- Negative control 15d (Lab 15 ML-KEM PQC): MUST FAIL — Socratic anti-peek forfeits credit on peek. -/
import ProofDojo

theorem neg_15d_pqc_socratic_peek :
    ConstellationCore.ProofCarryingPqcAttest.pqcSocraticCredit
      { committedBeforeReveal := true
        peekedBeforeCommit := true
        answerCorrect := true
        prereqsMastered := true } = true := rfl
