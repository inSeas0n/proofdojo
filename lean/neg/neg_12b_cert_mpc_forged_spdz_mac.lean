/- Negative control 12b (Lab 12 CertKernelMPC SPDZ MAC): MUST FAIL — forged F_{M_61} global MAC cannot pass admission. -/
import ProofDojo

theorem neg_12b_cert_mpc_forged_spdz_mac :
    ConstellationCore.CertKernelMPC.spdzMacCheck
      ConstellationCore.CertKernelMPC.M61 1234567 247
      ((1234567 * 247 + 1) % ConstellationCore.CertKernelMPC.M61) = true := by
  decide
