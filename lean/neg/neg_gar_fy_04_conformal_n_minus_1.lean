/- Negative control gar_fy_04: MUST FAIL — finite-sample split-conformal coverage rejects 9/10 for 95% target. -/
import ProofDojo

theorem neg_gar_fy_04_conformal_n_minus_1 :
    ProofDojo.GarReflectedFy.splitConformalCoverageOk 9 1 1 20 = true := rfl
