/- Negative control 14c (Lab 14 PCEK C2SP TLog): MUST FAIL — duplicate witness (`duplicateWitnessCount = 1`) fails closed. -/
import ProofDojo

theorem neg_14c_pcek_dup_witness :
    ConstellationCore.ProofCarryingExecKernel.tlogQuorumAdmit
      { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.tlog with duplicateWitnessCount := 1 } = true := rfl
