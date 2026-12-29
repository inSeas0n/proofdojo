/- Negative control 14a (Lab 14 PCEK OS Sandbox): MUST FAIL — missing F_SEAL_WRITE (`seals = 7`) fails closed. -/
import ProofDojo

theorem neg_14a_pcek_unsealed :
    ConstellationCore.ProofCarryingExecKernel.osSandboxAdmit
      { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.os with seals := 7 } = true := rfl
