/- Negative control gar_fy_02: MUST FAIL — cannot exceed maxReward upper clamp in GAR round. -/
import ProofDojo

theorem neg_gar_fy_02_reward_overflow :
    ProofDojo.GarReflectedFy.garProverMastery ProofDojo.GarReflectedFy.m02OverflowWitness = 250 := rfl
