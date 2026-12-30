/- Negative control 15a (Lab 15 ML-KEM PQC): MUST FAIL — KyberSlash hardware div > 0 fails closed. -/
import ProofDojo

theorem neg_15a_pqc_kyberslash_div :
    ConstellationCore.ProofCarryingPqcAttest.pqcAttestAdmit
      { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcAttestState with
        elfDivInstructions := 1 } = true := rfl
