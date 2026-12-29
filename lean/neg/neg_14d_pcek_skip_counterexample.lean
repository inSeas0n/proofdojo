/- Negative control 14d (Lab 14 PCEK Teaching Gate): MUST FAIL — skipping counterexample (`counterexampleTriggered = false`) fails closed. -/
import ProofDojo

theorem neg_14d_pcek_skip_counterexample :
    ConstellationCore.ProofCarryingExecKernel.teachingGateAdmit
      { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.teaching with counterexampleTriggered := false } = true := rfl
