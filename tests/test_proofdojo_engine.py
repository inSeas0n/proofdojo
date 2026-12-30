"""Unit, CLI, BugInjection, TempDir Mutant, Vendor Pin, Z3 Receipt, and Dual-TCB Tests for ProofDojo v1.0.0."""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from pathlib import Path

from proofdojo.cli import main as cli_main
from proofdojo.engine import (
    CURRICULUM_DAG,
    U32_MAX_LIMIT,
    C2spPeerDasState,
    LearnerState,
    MlsCommit,
    PartialShare,
    RealmWasiState,
    RegBounds32,
    RlvrEProcessState,
    TeachingZpdState,
    VeriWorldBundle,
    VwcPqPcsState,
    award_mastery,
    bft_quorum_safe,
    bft_roster_stats,
    buggy_bft_quorum_safe,
    buggy_c2sp_peerdas_admit,
    buggy_ebpf_alu32_access_safe,
    buggy_realm_wasi_admit,
    buggy_rlvr_zpd_admit,
    buggy_veriworld_control_admit,
    c2sp_peerdas_admit,
    canonical_veriworld_bundle,
    compute_zpd_frontier,
    ebpf_alu32_access_safe,
    effective_e_value,
    find_invalid_signer,
    frost_aggregate_safe,
    missing_prereq_mask,
    mk_subquorum_splitbrain,
    mls_commit_safe,
    peer_das_escape_bounded,
    quorum_overlap,
    realm_wasi_admit,
    refine_signed_nonneg,
    rlvr_eprocess_admit,
    rlvr_wealth_next,
    rlvr_zpd_mastery_admit,
    run_isolated_tempdir_mutant_checks,
    run_lab_exploit_demo,
    teaching_zpd_admit,
    u32_to_s32,
    veriworld_control_admit,
    vwc_advance_chunked_kem_ratchet,
    vwc_honest_quorum_overlap,
    wasi_cap_attenuate,
    wasi_cap_subset,
)

ROOT = Path(__file__).resolve().parent.parent
ALL_LAB_SLUGS = (
    "os-landlock",
    "crypto-frost",
    "decent-mls",
    "os-ebpf-alu32",
    "decent-bft-quorum",
    "gar-reflected-fy",
    "os-realm-wasi",
    "decent-c2sp-peerdas",
    "learning-rlvr-zpd",
    "veriworld-control",
    "decent-coop-pool",
    "cert-mpc-cdt",
    "real-code-cve",
    "proof-carrying-exec-kernel",
    "pqc-proof-attest",
)


def test_zpd_frontier_progression_and_fsrs_retention_gate() -> None:
    # Fresh learner sees only Lesson 1 (root).
    f0 = compute_zpd_frontier(LearnerState(), CURRICULUM_DAG)
    assert [n.slug for n in f0] == ["foundations-proof-kernel"]

    # Mastered Lesson 1 above 8500 bps unlocks OS Landlock and Crypto FROST (not rank-2 yet).
    f1 = compute_zpd_frontier(LearnerState((1,), {1: 9100}), CURRICULUM_DAG)
    assert [n.slug for n in f1] == ["os-landlock", "crypto-frost"]

    # Decayed retention (< 8500 bps) closes the ZPD frontier until review restores retention.
    f_decay = compute_zpd_frontier(LearnerState((1,), {1: 7900}), CURRICULUM_DAG)
    assert f_decay == []

    # Mastering 1, 2, 3 above floor unlocks Lessons 4 (MLS), 5 (eBPF ALU32), and 6 (BFT 3f+1).
    f2 = compute_zpd_frontier(
        LearnerState((1, 2, 3), {1: 9200, 2: 8800, 3: 8700}), CURRICULUM_DAG
    )
    assert [n.slug for n in f2] == ["decent-mls", "os-ebpf-alu32", "decent-bft-quorum"]

    # Mastering 1..6 above floor unlocks rank-3 Labs 7-9 + GAR/Reflected FY.
    f3 = compute_zpd_frontier(
        LearnerState((1, 2, 3, 4, 5, 6), {i: 9000 for i in range(1, 7)}), CURRICULUM_DAG
    )
    assert [n.slug for n in f3] == [
        "os-realm-wasi",
        "decent-c2sp-peerdas",
        "learning-rlvr-zpd",
        "gar-reflected-fy",
    ]

    # Mastering 1..10 above floor unlocks rank-4 Labs 10-12 (VeriWorldControl, CoopPool, CertMpcCdt).
    f4 = compute_zpd_frontier(
        LearnerState(tuple(range(1, 11)), {i: 9000 for i in range(1, 11)}), CURRICULUM_DAG
    )
    assert [n.slug for n in f4] == ["veriworld-control", "decent-coop-pool", "cert-mpc-cdt"]

    # Mastering 1..13 above floor unlocks Capstone Lab 13 (RealCodeCvePedagogy Pillar 52).
    f5 = compute_zpd_frontier(
        LearnerState(tuple(range(1, 14)), {i: 9000 for i in range(1, 14)}), CURRICULUM_DAG
    )
    assert [n.slug for n in f5] == ["real-code-cve"]

    # Mastering 1..14 above floor unlocks Flagship Lab 14 (ProofCarryingExecKernel Pillar 53).
    f6 = compute_zpd_frontier(
        LearnerState(tuple(range(1, 15)), {i: 9000 for i in range(1, 15)}), CURRICULUM_DAG
    )
    assert [n.slug for n in f6] == ["proof-carrying-exec-kernel"]

    # Mastering 1..15 above floor unlocks Lab 15 (PqcProofAttest Pillar 54 NIST FIPS 203 ML-KEM).
    f7 = compute_zpd_frontier(
        LearnerState(tuple(range(1, 16)), {i: 9000 for i in range(1, 16)}), CURRICULUM_DAG
    )
    assert [n.slug for n in f7] == ["pqc-proof-attest"]


def test_mastery_non_bypass() -> None:
    assert award_mastery(True, True, 8500, 8500) is True
    assert award_mastery(False, True, 9999, 8500) is False
    assert award_mastery(True, False, 9999, 8500) is False
    assert award_mastery(True, True, 8499, 8500) is False


def test_frost_identifiable_abort_and_mls_bounds() -> None:
    shares = [PartialShare(1, True), PartialShare(2, False), PartialShare(3, True)]
    assert find_invalid_signer(shares) == 2
    assert frost_aggregate_safe(2, 3, shares, True, "fresh") is False

    bad_mls = MlsCommit(3, 4, 4, 7, True, True, True, True)  # nodeIdx 7 == 2*4-1 (OOB)
    assert mls_commit_safe(bad_mls) is False


def test_ebpf_alu32_refinement_and_bft_quorum_splitbrain() -> None:
    # Lab 4: CVE sign-extension confusion (0xFFFFFFFF == -1 in s32)
    cve_bounds = RegBounds32(U32_MAX_LIMIT, U32_MAX_LIMIT, -1, -1)
    assert u32_to_s32(U32_MAX_LIMIT) == -1
    assert ebpf_alu32_access_safe(cve_bounds, 0, 64) is False
    assert buggy_ebpf_alu32_access_safe(cve_bounds, 0, 64) is True

    refined = refine_signed_nonneg(RegBounds32(0, U32_MAX_LIMIT, -128, 31))
    assert refined == RegBounds32(0, 2147483647, 0, 31)
    assert ebpf_alu32_access_safe(RegBounds32(0, 31, 0, 31), 8, 64) is True

    # Lab 5: BFT 3f+1 quorum intersection vs q = 2f split-brain
    assert bft_quorum_safe(4, 1, 3, 3) is True
    assert bft_quorum_safe(4, 1, 2, 2) is False
    assert buggy_bft_quorum_safe(4, 1, 2, 2) is True
    for f in (1, 2, 3):
        stats = bft_roster_stats(mk_subquorum_splitbrain(f))
        assert stats["n"] == 3 * f + 1
        assert stats["byz"] == f
        assert stats["q1"] == 2 * f
        assert stats["q2"] == 2 * f
        assert stats["honest_overlap"] == 0


def test_all_fifteen_bug_injection_exploit_demos_catch_bugs() -> None:
    for slug in ALL_LAB_SLUGS:
        res = run_lab_exploit_demo(slug)
        assert res["bug_caught"] is True, res
    alias_res = run_lab_exploit_demo("pcek")
    assert alias_res["bug_caught"] is True
    assert alias_res["lab"] == "proof-carrying-exec-kernel"
    pqc_alias = run_lab_exploit_demo("mlkem")
    assert pqc_alias["bug_caught"] is True
    assert pqc_alias["lab"] == "pqc-proof-attest"


def test_lab10_veriworld_control_invariants_and_pq_pcs_healing() -> None:
    canon = canonical_veriworld_bundle()
    assert veriworld_control_admit(canon) is True
    healed = vwc_advance_chunked_kem_ratchet(canon.crypto, canon.msg_epoch)
    assert healed.adv_knows_key is False
    assert healed.prior_state_stolen is False
    assert healed.epoch == canon.crypto.epoch + 1
    assert vwc_honest_quorum_overlap(7, 2, 5, 5) == 1

    bad_chunks = VeriWorldBundle(
        os=canon.os,
        allow_mask=canon.allow_mask,
        req_mask=canon.req_mask,
        crypto=VwcPqPcsState(7, 2, 4, True, True, True, True, True, True),
        msg_epoch=8,
        decent=canon.decent,
        learning=canon.learning,
        teaching=canon.teaching,
        oss=canon.oss,
    )
    assert veriworld_control_admit(bad_chunks) is False
    assert buggy_veriworld_control_admit(bad_chunks) is True


def test_veriepoch_labs_7_to_9_invariants_and_counterexamples() -> None:
    # Lab 7: Confidential Realm + WASI transitive 16-bit attenuation
    hop1 = wasi_cap_attenuate(0x00FF, 0x003F)
    hop2 = wasi_cap_attenuate(hop1, 0x000F)
    assert wasi_cap_subset(hop2, 0x00FF) is True
    dbg_realm = RealmWasiState(True, True, False, 0, 255, 15, 15, 0)
    assert realm_wasi_admit(dbg_realm) is False
    assert buggy_realm_wasi_admit(dbg_realm) is True

    # Lab 8: C2SP witness quorum overlap & EIP-7594 PeerDAS exact integer bound
    assert quorum_overlap(5, 5, 7) > 2
    assert peer_das_escape_bounded(1, 65536, 16) is True
    assert peer_das_escape_bounded(2, 65536, 16) is False
    under_c2sp = C2spPeerDasState(4, 1, 2, 2, 0, 1, 100, 120, True, 64, 16, 16, 16)
    assert c2sp_peerdas_admit(under_c2sp) is False
    assert buggy_c2sp_peerdas_admit(under_c2sp) is True

    # Lab 9: Anytime-valid e-process RLVR Ville gate + Q-Matrix blame localization
    null_rlvr = RlvrEProcessState(True, True, True, 1_000_000, 20, 1_000_000, 1_000_000)
    assert rlvr_wealth_next(null_rlvr) == 1_000_000
    assert rlvr_eprocess_admit(null_rlvr) is False
    hack_rlvr = RlvrEProcessState(True, False, True, 1_000_000, 20, 10_000_000, 5_000_000)
    assert effective_e_value(hack_rlvr) == 0
    assert rlvr_wealth_next(hack_rlvr) == 0
    valid_zpd = TeachingZpdState(True, 7, 15, 500, 510, 50, True, True)
    assert missing_prereq_mask(valid_zpd) == 0
    assert teaching_zpd_admit(valid_zpd) is True
    assert rlvr_zpd_mastery_admit(hack_rlvr, valid_zpd) is False
    assert buggy_rlvr_zpd_admit(hack_rlvr, valid_zpd) is True
    missing_zpd = TeachingZpdState(True, 7, 3, 500, 510, 50, True, True)
    assert missing_prereq_mask(missing_zpd) == 4
    assert teaching_zpd_admit(missing_zpd) is False


def test_isolated_tempdir_mutants_all_caught_and_live_repo_unchanged() -> None:
    report = run_isolated_tempdir_mutant_checks(ROOT)
    assert report["mutants_total"] == 14
    assert report["mutants_caught"] == 14
    assert report["all_caught"] is True
    assert report["live_repo_unchanged"] is True
    assert report["live_sha256_before"] == report["live_sha256_after"]
    assert all(m["status"] == "PASS_BUG_CAUGHT" for m in report["mutants"])


def test_cli_smoke_curriculum_and_labs(capsys) -> None:
    assert cli_main(["curriculum", "--mastered", "1", "--retention-bps", "9000"]) == 0
    out = json.loads(capsys.readouterr().out)
    assert [x["slug"] for x in out["zpd_frontier"]] == ["os-landlock", "crypto-frost"]

    for slug in ALL_LAB_SLUGS:
        assert cli_main(["lab", slug, "--demo-exploit"]) == 0
        lab_out = json.loads(capsys.readouterr().out)
        assert lab_out["exploit_demo"]["bug_caught"] is True


def test_constellation_core_pin_matches_vendored_file() -> None:
    pin = json.loads((ROOT / "artifacts" / "constellation_core_pin.json").read_text("utf-8"))
    vendor_path = ROOT / pin["vendored_path"]
    raw = vendor_path.read_bytes()
    assert b"\r\n" not in raw, "Vendored ConstellationCoreSingle.lean must be LF-only"
    assert len(raw) == pin["bytes"]
    assert hashlib.sha256(raw).hexdigest() == pin["sha256"]


def test_z3_24_law_receipt_and_dual_tcb_audit() -> None:
    z3_receipt = json.loads((ROOT / "artifacts" / "z3_proofdojo_receipts.json").read_text("utf-8"))
    assert z3_receipt["all_passed"] is True
    assert z3_receipt["summary"]["laws_passed"] == 24
    assert z3_receipt["summary"]["guards_necessary"] == z3_receipt["summary"]["guards_total"]
    assert z3_receipt["summary"]["implies_used"] == 0

    proc = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "trust_audit.py"), "--self-test", "--root", str(ROOT)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    tcb = json.loads(proc.stdout)
    assert tcb["passed"] is True
    assert tcb["anti_goodhart_vendor_excluded"] is True
    assert 0 < tcb["beta_audit_ex_vendor_pct"] <= 5.0


def test_cli_verify_receipt_roundtrip_and_tamper_reject(tmp_path: Path, capsys) -> None:
    from proofdojo.engine import generate_mastery_receipt

    rcpt = generate_mastery_receipt(
        learner_id="learner-unit",
        completed_labs_mask=0x3FFF,
        counterexample_witness_hash=104_729,
        fsrs_stability_bps=1849,
        wasm_sha256_prefix="63f84a35b92fda99",
        k8_traps_caught=7,
    )
    fp = tmp_path / "receipt.json"
    fp.write_text(json.dumps(rcpt, indent=2) + "\n", encoding="utf-8", newline="\n")
    assert cli_main(["verify-receipt", "--file", str(fp)]) == 0
    out_ok = json.loads(capsys.readouterr().out)
    assert out_ok["valid"] is True
    assert out_ok["completed_labs_count"] == 14

    rcpt_bad = dict(rcpt)
    rcpt_bad["k8_traps_caught"] = 6
    assert cli_main(["verify-receipt", "--json", json.dumps(rcpt_bad)]) == 1
    out_bad = json.loads(capsys.readouterr().out)
    assert out_bad["valid"] is False
