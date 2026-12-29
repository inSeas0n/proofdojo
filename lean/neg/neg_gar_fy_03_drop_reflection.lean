/- Negative control gar_fy_03: MUST FAIL — dropping reflection term breaks 3-gap reflected FY identity. -/
import ProofDojo

theorem neg_gar_fy_03_drop_reflection :
    ProofDojo.GarReflectedFy.ratEqB
      (ProofDojo.GarReflectedFy.reflectedFyScore ProofDojo.GarReflectedFy.m03ReflectionWitness)
      (ProofDojo.GarReflectedFy.buggyReflectedFyGap3M03 ProofDojo.GarReflectedFy.m03ReflectionWitness) = true := rfl
