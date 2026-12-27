/- Negative control 02: MUST FAIL — Landlock cannot escalate read-only parent (1) to bit 1. -/
import ProofDojo

theorem neg_02_landlock_escalate :
    ProofDojo.Spec.capHasBit (ProofDojo.Labs.OsLandlock.restrictSelf 1 3) 1 = true := rfl
