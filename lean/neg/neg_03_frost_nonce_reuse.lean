/- Negative control 03: MUST FAIL — FROST cannot sign with an already-consumed nonce. -/
import ProofDojo

theorem neg_03_frost_nonce_reuse :
    ProofDojo.Labs.CryptoFrost.frostAggregateSafe 2 3 [⟨1, true⟩, ⟨2, true⟩] true .consumed = true := rfl
