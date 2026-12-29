/- Negative control 11a (Lab 11 CoopProofPool Sybil): MUST FAIL — splitting weight 2 into [1, 1] cannot amplify pro-rata credit. -/
import ProofDojo

theorem neg_11a_coop_sybil_amplify :
    ConstellationCore.CoopPoolReciprocity.sybilSplitCredit 5 2 [1, 1] >
    (5 * ConstellationCore.CoopPoolReciprocity.sumWeights [1, 1]) / 2 := by
  decide
