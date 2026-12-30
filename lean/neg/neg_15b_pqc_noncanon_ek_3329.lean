/- Negative control 15b (Lab 15 ML-KEM PQC): MUST FAIL — FIPS 203 §7.2 rejects coefficient 3329. -/
import ProofDojo

theorem neg_15b_pqc_noncanon_ek_3329 :
    ConstellationCore.ProofCarryingPqcAttest.pqcEkAllCanonicalB [0, 3329] = true := rfl
