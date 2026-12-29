/- Negative control 10: MUST FAIL — Lab 10 VeriWorldControl PQ-PCS rejects incomplete ML-KEM chunks (2/4). -/
import ProofDojo

theorem neg_10_vwc_pq_pcs_incomplete :
    ConstellationCore.VeriWorldControl.pqPcsTransitionAdmit
      { ConstellationCore.VeriWorldControl.canonicalBundle.crypto with
        chunksReceived := 2, chunksTotal := 4 } 8 = true := rfl
