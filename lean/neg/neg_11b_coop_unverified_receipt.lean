/- Negative control 11b (Lab 11 CoopProofPool Receipt): MUST FAIL — advisorHint = true cannot force admission of an unverified receipt. -/
import ProofDojo

theorem neg_11b_coop_unverified_receipt :
    ConstellationCore.CoopPoolReciprocity.receiptAdmitted
      ⟨49153, 49153, false, true, 120, 99, true⟩ = true := by
  decide
