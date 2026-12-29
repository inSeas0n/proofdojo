/- Negative control 11 (Lab 10 CertKernelMPC SPDZ MAC): MUST FAIL — forged F_{M_61} global MAC cannot pass admission. -/
import ProofDojo

theorem neg_11_cert_mpc_forged_spdz_mac :
    ProofDojo.Labs.CertMpcCdt.certMpcCdtAdmit
      { ProofDojo.Labs.CertMpcCdt.validCertMpcCdtState with
        openedMac := (ProofDojo.Labs.CertMpcCdt.validCertMpcCdtState.openedMac + 1) % ProofDojo.Labs.CertMpcCdt.M61 } = true := rfl
