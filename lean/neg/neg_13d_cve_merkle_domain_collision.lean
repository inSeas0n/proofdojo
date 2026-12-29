/- Negative control 13d (Lab 13 RealCodeCve CometBFT Merkle): MUST FAIL — leaf/inner domain tag collision (0x00 vs 0x00) rejected. -/
import ProofDojo

theorem neg_13d_cve_merkle_domain_collision :
    ConstellationCore.RealCodeCvePedagogy.cometBftQuorumMerkleOk 7 2 5 5 0 0 = true := rfl
