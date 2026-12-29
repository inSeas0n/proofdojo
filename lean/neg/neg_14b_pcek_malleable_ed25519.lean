/- Negative control 14b (Lab 14 PCEK Crypto Receipt): MUST FAIL — malleable Ed25519 scalar (`sCanonical = false`) fails closed. -/
import ProofDojo

theorem neg_14b_pcek_malleable_ed25519 :
    ConstellationCore.ProofCarryingExecKernel.cryptoReceiptAdmit
      { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.crypto with sCanonical := false } = true := rfl
