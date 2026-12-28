/- Negative control 07 (OS Realm+WASI): MUST FAIL — enabled hardware debug strap cannot pass admission. -/
import ProofDojo

theorem neg_07_realm_debug_enabled :
    ProofDojo.Labs.OsRealmWasi.realmWasiAdmit
      ⟨true, true, false, 0, 255, 15, 15, 0⟩ = true := rfl
