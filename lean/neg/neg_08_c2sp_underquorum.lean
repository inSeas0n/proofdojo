/- Negative control 08 (C2SP + PeerDAS): MUST FAIL — under-quorum threshold (2t <= n + f) cannot pass admission. -/
import ProofDojo

theorem neg_08_c2sp_underquorum :
    ProofDojo.Labs.DecentC2spPeerDas.c2spPeerDasAdmit
      ⟨4, 1, 2, 2, 0, 1, 100, 120, true, 64, 16, 16, 16⟩ = true := rfl
