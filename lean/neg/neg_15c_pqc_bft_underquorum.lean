/- Negative control 15c (Lab 15 ML-KEM PQC): MUST FAIL — BFT witness under-quorum (2 < 3 for n=4,f=1). -/
import ProofDojo

theorem neg_15c_pqc_bft_underquorum :
    ConstellationCore.ProofCarryingPqcAttest.pqcAttestAdmit
      { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcAttestState with
        validDistinctSigners := 2 } = true := rfl
