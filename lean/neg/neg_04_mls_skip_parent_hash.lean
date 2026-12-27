/- Negative control 04: MUST FAIL — MLS TreeKEM cannot accept commit with invalid parent-hash. -/
import ProofDojo

theorem neg_04_mls_skip_parent_hash :
    ProofDojo.Labs.DecentMls.mlsCommitSafe ⟨7, 8, 4, 3, false, true, true, true⟩ = true := rfl
