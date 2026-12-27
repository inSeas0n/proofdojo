/- Negative control (eBPF ALU32): MUST FAIL — cannot bypass sign-extension check on 0xFFFFFFFF (-1). -/
import ProofDojo

theorem neg_02_ebpf_alu32_sign_bypass :
    ProofDojo.Labs.OsEbpfAlu32.ebpfAlu32AccessSafe
      ProofDojo.Labs.OsEbpfAlu32.cveAlu32SignBounds 0 64 = true := rfl
