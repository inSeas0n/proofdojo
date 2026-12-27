/- Negative control (BFT 3f+1 Quorum): MUST FAIL — sub-quorum q = 2f = 2 cannot pass BFT safety. -/
import ProofDojo

theorem neg_03_bft_subquorum_splitbrain :
    ProofDojo.Labs.DecentBftQuorum.bftQuorumSafe 4 1 2 2 = true := rfl
