"""Deterministic & Hard-Negative Tests for ProofDojo v1.2.0 CTL/KeyWi & Horizon II-V Pedagogy."""

from __future__ import annotations

import hashlib
import json
import re
import struct
from fractions import Fraction
from pathlib import Path

import pytest

from proofdojo.cli import main as cli_main
from proofdojo.ctl_keywi import (
    KEYWI_MAGIC,
    LEAF_PREFIX,
    NODE_PREFIX,
    STH_DOMAIN_TAG,
    build_ctl_consistency_proof,
    build_ctl_inclusion_proof,
    build_mastery_pcab,
    canonical_json_bytes,
    ctl_leaf_hash,
    ctl_merkle_root,
    ctl_node_hash,
    emit_keywi_mastery_stamp,
    sth_preimage,
    verify_ctl_consistency_proof,
    verify_ctl_inclusion_proof,
    verify_keywi_mastery_stamp,
)
from proofdojo.engine import generate_mastery_receipt
from proofdojo.horizon_pedagogy import (
    DEFAULT_EMBARGOED_REPOS,
    AttemptRecord,
    KnowledgeItem,
    check_item_firewall,
    compute_kst_outer_fringe,
    grade_lakatos_contrastive,
    is_mastered_e_value,
    load_embargoed_repos,
    schedule_zpdes_next,
    update_e_value,
)

RESEARCH_CTL_LOG = Path(
    r"C:\Antigravity\Research\connectome_2027_stage0\results\ctl_v1_public_log.json"
)
RESEARCH_CTL_ROOT = Path(
    r"C:\Antigravity\Research\connectome_2027_stage0\results\ctl_v1_root.json"
)
RESEARCH_FREEZE_LEDGER = Path(
    r"C:\Antigravity\Research\decision_workbench\constellation_freeze_ledger.json"
)
EXPECTED_CTL_V1_ROOT = "b70aa6bdff1b007f235f71615b68fd6b860a34c8492272260b10de6a75ca7aee"


def _sample_receipt() -> dict[str, object]:
    return {
        "lab_slug": "os-landlock",
        "labs_passed": ["foundations-proof-kernel", "os-landlock"],
        "pass_count": 2,
        "learner_id": "learner-v120",
        "split": "ACADEMY_OPEN",
        "open_record_safe": True,
    }


# ---------------------------------------------------------------------------
# 1. RFC-6962 CTL v1 & 60-Byte STH v1 Parity Tests
# ---------------------------------------------------------------------------


def test_canonical_json_bytes_matches_pcab_ctl_format() -> None:
    obj = {"z": 1, "a": {"d": True, "b": "caf\u00e9"}, "m": [3, 2, 1]}
    raw = canonical_json_bytes(obj)
    assert raw == b'{"a":{"b":"caf\\u00e9","d":true},"m":[3,2,1],"z":1}'
    assert b" " not in raw


def test_ctl_leaf_and_node_domain_separation() -> None:
    raw = b"proofdojo-leaf-data"
    lh = ctl_leaf_hash(raw)
    assert lh == hashlib.sha256(LEAF_PREFIX + raw).digest()
    assert lh != hashlib.sha256(raw).digest(), "RFC-6962 0x00 leaf prefix must be enforced"

    # Second-preimage resistance: 64-byte leaf != internal node over its two 32-byte halves
    left = ctl_leaf_hash(b"left")
    right = ctl_leaf_hash(b"right")
    nh = ctl_node_hash(left, right)
    assert nh == hashlib.sha256(NODE_PREFIX + left + right).digest()
    assert nh != ctl_leaf_hash(left + right)


def test_ctl_merkle_root_and_inclusion_proofs_small_trees() -> None:
    assert ctl_merkle_root([]) == hashlib.sha256(b"").digest()
    for n in (1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17):
        payloads = [{"id": i, "tag": f"leaf-{i}"} for i in range(n)]
        hashes = [ctl_leaf_hash(p) for p in payloads]
        root = ctl_merkle_root(hashes)
        for idx in range(n):
            proof = build_ctl_inclusion_proof(hashes, idx)
            assert verify_ctl_inclusion_proof(payloads[idx], idx, n, proof, root) is True
            # Tampered leaf must fail
            bad_leaf = {"id": idx, "tag": f"leaf-{idx}-tampered"}
            assert verify_ctl_inclusion_proof(bad_leaf, idx, n, proof, root) is False
            # Wrong index must fail when n > 1
            if n > 1:
                wrong_idx = (idx + 1) % n
                assert verify_ctl_inclusion_proof(payloads[idx], wrong_idx, n, proof, root) is False
            # Tampered root must fail
            bad_root = bytes([root[0] ^ 0x01]) + root[1:]
            assert verify_ctl_inclusion_proof(payloads[idx], idx, n, proof, bad_root) is False


def test_ctl_bit_exact_parity_against_research_stage0_fixture() -> None:
    if not RESEARCH_CTL_LOG.is_file() or not RESEARCH_CTL_ROOT.is_file():
        pytest.skip("Read-only external Research CTL fixture not present in standalone CI")

    log_data = json.loads(RESEARCH_CTL_LOG.read_text(encoding="utf-8"))
    root_data = json.loads(RESEARCH_CTL_ROOT.read_text(encoding="utf-8"))

    assert log_data["tree_size"] == 119
    assert root_data["tree_size"] == 119
    assert log_data["root_hash"] == EXPECTED_CTL_V1_ROOT
    assert root_data["root_hash"] == EXPECTED_CTL_V1_ROOT

    leaves = log_data["leaves"]
    assert len(leaves) == 119

    recomputed_hashes: list[bytes] = []
    for i, entry in enumerate(leaves):
        assert entry["index"] == i
        lh = ctl_leaf_hash(entry["pcab"])
        assert lh.hex() == entry["leaf_hash"], f"Leaf hash mismatch at index {i}"
        recomputed_hashes.append(lh)
        assert (
            verify_ctl_inclusion_proof(
                entry["pcab"], i, 119, entry["inclusion_proof"], EXPECTED_CTL_V1_ROOT
            )
            is True
        )

    recomputed_root = ctl_merkle_root(recomputed_hashes)
    assert recomputed_root.hex() == EXPECTED_CTL_V1_ROOT

    # Consistency check against recorded split 59 -> 119
    cs = root_data["consistency_self_check"]
    first_size = int(cs["first_size"])
    first_root = ctl_merkle_root(recomputed_hashes[:first_size])
    assert first_root.hex() == cs["first_root"]
    cproof = build_ctl_consistency_proof(recomputed_hashes, first_size, 119)
    assert len(cproof) == int(cs["proof_hashes"])
    assert (
        verify_ctl_consistency_proof(first_size, 119, first_root, recomputed_root, cproof) is True
    )

    # Hard-negative: flip 1 bit in inclusion proof[0] for leaf 0 -> rejected
    p0 = list(leaves[0]["inclusion_proof"])
    tampered_node = bytes.fromhex(p0[0])
    tampered_node = bytes([tampered_node[0] ^ 0x80]) + tampered_node[1:]
    p0[0] = tampered_node.hex()
    assert verify_ctl_inclusion_proof(leaves[0]["pcab"], 0, 119, p0, EXPECTED_CTL_V1_ROOT) is False


def test_sth_preimage_exact_60_bytes_matches_go_wire_layout() -> None:
    tree_size = 119
    ts_utc = 1_798_862_186
    msg = sth_preimage(tree_size, ts_utc, EXPECTED_CTL_V1_ROOT)
    assert len(msg) == 60
    assert msg[0:12] == STH_DOMAIN_TAG == b"CTL1-STH-V1\x00"
    assert struct.unpack(">Q", msg[12:20])[0] == tree_size
    assert struct.unpack(">Q", msg[20:28])[0] == ts_utc
    assert msg[28:60] == bytes.fromhex(EXPECTED_CTL_V1_ROOT)


def test_sth_preimage_rejects_invalid_inputs() -> None:
    with pytest.raises(ValueError):
        sth_preimage(0, 100, EXPECTED_CTL_V1_ROOT)
    with pytest.raises(ValueError):
        sth_preimage(-1, 100, EXPECTED_CTL_V1_ROOT)
    with pytest.raises(ValueError):
        sth_preimage(1, -1, EXPECTED_CTL_V1_ROOT)
    with pytest.raises(ValueError):
        sth_preimage(True, 100, EXPECTED_CTL_V1_ROOT)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        sth_preimage(1, 100, "abcd")
    with pytest.raises(ValueError):
        sth_preimage(1, 100, "z" * 64)


# ---------------------------------------------------------------------------
# 2. KeyWi Optical Proof Stamp Emission & Fail-Closed Tamper Tests
# ---------------------------------------------------------------------------


def test_keywi_svg_determinism_lf_only_zero_cdn_and_magic() -> None:
    rcpt = _sample_receipt()
    svg1 = emit_keywi_mastery_stamp(rcpt)
    svg2 = emit_keywi_mastery_stamp(rcpt)
    assert svg1 == svg2, "KeyWi SVG must be strictly deterministic"
    assert "\r" not in svg1, "KeyWi SVG must be LF-only"

    # Zero external http(s) URLs other than the exact SVG XML namespace
    scrubbed = svg1.replace('xmlns="http://www.w3.org/2000/svg"', "", 1)
    assert "http://" not in scrubbed.lower()
    assert "https://" not in scrubbed.lower()

    m = re.search(r'data-keywi-hex="([0-9a-f]+)"', svg1)
    assert m is not None
    raw = bytes.fromhex(m.group(1))
    assert raw[0:2] == KEYWI_MAGIC == b"KW"
    assert raw[2] == 1
    assert svg1.count("<circle ") == 6  # 3 dual-ring corner registration beacons
    assert svg1.count("<polygon ") == 2 * len(raw)

    vrep = verify_keywi_mastery_stamp(svg1, expected_receipt=rcpt)
    assert vrep["valid"] is True
    assert vrep["receipt_matched"] is True
    assert vrep["lab_slug"] == "os-landlock"
    assert vrep["pass_count"] == 2
    assert vrep["leaf_hash"] == ctl_leaf_hash(build_mastery_pcab(rcpt)).hex()


def test_keywi_roundtrip_with_official_proofdojo_mastery_receipt() -> None:
    rcpt = generate_mastery_receipt(
        learner_id="learner-unit",
        completed_labs_mask=0x3FFF,
        counterexample_witness_hash=104_729,
        fsrs_stability_bps=1849,
        wasm_sha256_prefix="63f84a35b92fda99",
        k8_traps_caught=7,
    )
    svg = emit_keywi_mastery_stamp(rcpt)
    rep = verify_keywi_mastery_stamp(svg, expected_receipt=rcpt)
    assert rep["valid"] is True
    assert rep["receipt_matched"] is True
    assert rep["pass_count"] == 14
    assert rep["lab_slug"] == "mastery-mask-0x3fff"


def test_keywi_rejects_1bit_tamper_in_data_keywi_hex() -> None:
    rcpt = _sample_receipt()
    svg = emit_keywi_mastery_stamp(rcpt)
    m = re.search(r'data-keywi-hex="([0-9a-f]+)"', svg)
    assert m is not None
    orig_hex = m.group(1)
    orig_bytes = bytearray(bytes.fromhex(orig_hex))

    # Flip 1 bit in magic, pass_count, slug, leaf_hash, and integrity_tag
    for byte_pos in (0, 4, 8, len(orig_bytes) - 40, len(orig_bytes) - 1):
        mut = bytearray(orig_bytes)
        mut[byte_pos] ^= 0x01
        tampered_svg = svg.replace(orig_hex, mut.hex(), 1)
        rep = verify_keywi_mastery_stamp(tampered_svg)
        assert rep["valid"] is False, f"1-bit tamper at byte {byte_pos} was not rejected"


def test_keywi_rejects_tampered_visible_svg_label_passes_metadata_and_polygon() -> None:
    rcpt = _sample_receipt()
    svg = emit_keywi_mastery_stamp(rcpt)

    # Tampered data-keywi-label
    t_label = svg.replace('data-keywi-label="os-landlock"', 'data-keywi-label="crypto-frost"', 1)
    assert verify_keywi_mastery_stamp(t_label)["valid"] is False

    # Tampered data-keywi-passes
    t_passes = svg.replace('data-keywi-passes="2"', 'data-keywi-passes="99"', 1)
    assert verify_keywi_mastery_stamp(t_passes)["valid"] is False

    # Tampered visible SVG title text
    t_text = svg.replace("2 PASS", "15 PASS", 1)
    assert verify_keywi_mastery_stamp(t_text)["valid"] is False

    # Tampered <metadata>
    t_meta = svg.replace('"pass_count":2', '"pass_count":99', 1)
    assert verify_keywi_mastery_stamp(t_meta)["valid"] is False

    # Tampered single <polygon> fill color
    t_poly = re.sub(r'(<polygon points="[^"]+" fill=")(#[0-9A-F]{6})("/>)', r"\1#000000\3", svg, count=1)
    assert t_poly != svg
    assert verify_keywi_mastery_stamp(t_poly)["valid"] is False


def test_keywi_rejects_missing_malformed_hex_and_external_urls() -> None:
    rcpt = _sample_receipt()
    svg = emit_keywi_mastery_stamp(rcpt)

    assert verify_keywi_mastery_stamp("")["valid"] is False
    assert verify_keywi_mastery_stamp("<not-valid-xml")["valid"] is False
    assert verify_keywi_mastery_stamp("<!DOCTYPE svg>" + svg)["valid"] is False

    # Missing data-keywi-hex
    no_hex = re.sub(r' data-keywi-hex="[0-9a-f]+"', "", svg)
    assert verify_keywi_mastery_stamp(no_hex)["valid"] is False

    # Truncated data-keywi-hex
    short_hex = re.sub(r'data-keywi-hex="[0-9a-f]+"', 'data-keywi-hex="4b57010001"', svg)
    assert verify_keywi_mastery_stamp(short_hex)["valid"] is False

    # Injected external URL / <script>
    with_url = svg.replace("</svg>", '<text>https://cdn.evil.example/x.js</text></svg>')
    assert verify_keywi_mastery_stamp(with_url)["valid"] is False
    with_script = svg.replace("</svg>", "<script>alert(1)</script></svg>")
    assert verify_keywi_mastery_stamp(with_script)["valid"] is False


def test_keywi_rejects_wrong_expected_receipt() -> None:
    rcpt_a = _sample_receipt()
    rcpt_b = dict(rcpt_a, pass_count=3)
    svg_a = emit_keywi_mastery_stamp(rcpt_a)
    rep = verify_keywi_mastery_stamp(svg_a, expected_receipt=rcpt_b)
    assert rep["valid"] is False
    assert any("mismatch" in err for err in rep["errors"])


def test_keywi_emit_rejects_embargoed_and_holdout_receipts() -> None:
    for bad_split in ("HOLDOUT_EVAL", "PRIVATE_HOLDOUT", "EMBARGOED", ""):
        bad = dict(_sample_receipt(), split=bad_split)
        with pytest.raises(ValueError):
            emit_keywi_mastery_stamp(bad)

    with pytest.raises(ValueError):
        emit_keywi_mastery_stamp(dict(_sample_receipt(), open_record_safe=False))

    for repo in sorted(DEFAULT_EMBARGOED_REPOS):
        with pytest.raises(ValueError):
            emit_keywi_mastery_stamp(dict(_sample_receipt(), repo=repo))
        with pytest.raises(ValueError):
            emit_keywi_mastery_stamp(dict(_sample_receipt(), lab_slug=f"lab-{repo}"))


# ---------------------------------------------------------------------------
# 3. Wall-W4 & Split Isolation Firewall Tests (Hard-Negative)
# ---------------------------------------------------------------------------


def test_wall_w4_firewall_rejects_all_four_embargoed_repos() -> None:
    expected_four = {"biscuit-codecert", "nostr-codecert", "quinn-codecert", "rbpf-codecert"}
    assert expected_four.issubset(DEFAULT_EMBARGOED_REPOS)

    for repo in sorted(expected_four):
        ok1, r1 = check_item_firewall({"item_id": "x1", "split": "ACADEMY_OPEN", "repo": repo})
        assert ok1 is False and "embargoed_repo" in r1
        ok2, r2 = check_item_firewall({"item_id": "x2", "split": "ACADEMY_OPEN", "source_repo": repo})
        assert ok2 is False and "embargoed_repo" in r2
        ok3, r3 = check_item_firewall({"item_id": "x3", "split": "ACADEMY_OPEN", "slug": f"drill-{repo}"})
        assert ok3 is False and "embargoed_repo" in r3
        ok4, r4 = check_item_firewall({"item_id": "x4", "split": "ACADEMY_OPEN", "tags": ["crypto", repo]})
        assert ok4 is False and "embargoed_repo" in r4


def test_wall_w4_firewall_loads_constellation_freeze_ledger() -> None:
    offline = load_embargoed_repos(Path("/nonexistent/constellation_freeze_ledger.json"))
    assert DEFAULT_EMBARGOED_REPOS.issubset(offline)

    if RESEARCH_FREEZE_LEDGER.is_file():
        loaded = load_embargoed_repos(RESEARCH_FREEZE_LEDGER)
        assert {"biscuit-codecert", "nostr-codecert", "quinn-codecert", "rbpf-codecert"}.issubset(
            loaded
        )


def test_split_isolation_firewall_rejects_holdout_and_unknown_splits() -> None:
    ok_open, reason_open = check_item_firewall(
        {"item_id": "lab-1", "split": "ACADEMY_OPEN", "repo": "proofdojo"}
    )
    assert ok_open is True and reason_open == "admitted"

    for bad_split in ("HOLDOUT_EVAL", "PRIVATE_HOLDOUT", "EMBARGOED", "", None, "UNKNOWN_SPLIT"):
        ok, reason = check_item_firewall(
            {"item_id": "lab-bad", "split": bad_split, "repo": "proofdojo"}
        )
        assert ok is False, f"Split {bad_split!r} must be rejected fail-closed"
        assert reason != "admitted"

    ok_missing, reason_missing = check_item_firewall({"item_id": "lab-nosplit", "repo": "proofdojo"})
    assert ok_missing is False and reason_missing == "missing_or_invalid_split"


# ---------------------------------------------------------------------------
# 4. KST Outer-Fringe, Exact-Rational e-Value & Non-Starving ZPDES Tests
# ---------------------------------------------------------------------------


def test_kst_outer_fringe_prerequisites_and_firewall_exclusion() -> None:
    items = [
        KnowledgeItem("k0", (), "ACADEMY_OPEN", "proofdojo"),
        KnowledgeItem("k1", ("k0",), "ACADEMY_OPEN", "proofdojo"),
        KnowledgeItem("k2", ("k0",), "ACADEMY_OPEN", "proofdojo"),
        KnowledgeItem("k3", ("k1", "k2"), "ACADEMY_OPEN", "proofdojo"),
        KnowledgeItem("holdout-secret", (), "HOLDOUT_EVAL", "proofdojo"),
        KnowledgeItem("embargo-quinn", (), "ACADEMY_OPEN", "quinn-codecert"),
    ]
    f0 = compute_kst_outer_fringe(items, mastered_ids=set())
    assert [it.item_id for it in f0] == ["k0"]

    f1 = compute_kst_outer_fringe(items, mastered_ids={"k0"})
    assert [it.item_id for it in f1] == ["k1", "k2"]

    f2 = compute_kst_outer_fringe(items, mastered_ids={"k0", "k1"})
    assert [it.item_id for it in f2] == ["k2"]

    f3 = compute_kst_outer_fringe(items, mastered_ids={"k0", "k1", "k2"})
    assert [it.item_id for it in f3] == ["k3"]

    with pytest.raises(ValueError):
        compute_kst_outer_fringe(items, mastered_ids=set(), raise_on_violation=True)


def test_e_value_exact_rational_martingale_and_ville_stopping() -> None:
    e_val = Fraction(1, 1)
    alpha = Fraction(1, 20)
    # 6 genuine passes: (8/5)^6 = 262144/15625 = 16.777216 < 20
    for _ in range(6):
        e_val = update_e_value(e_val, AttemptRecord("k1", passed=True, peeked=False, mutants_killed=2, mutants_total=2))
    assert e_val == Fraction(8, 5) ** 6
    assert is_mastered_e_value(e_val, alpha=alpha) is False

    # 7th genuine pass: (8/5)^7 = 2097152/78125 = 26.8435456 >= 20 -> mastered
    e_val = update_e_value(e_val, AttemptRecord("k1", passed=True, peeked=False, mutants_killed=2, mutants_total=2))
    assert e_val == Fraction(8, 5) ** 7
    assert is_mastered_e_value(e_val, alpha=alpha) is True

    # Failure multiplies by exactly 2/5
    e_after_fail = update_e_value(Fraction(1, 1), AttemptRecord("k1", passed=False))
    assert e_after_fail == Fraction(2, 5)


def test_e_value_anti_hint_gaming_peek_zero_credit_cap() -> None:
    e_val = Fraction(1, 1)
    for _ in range(50):
        e_val = update_e_value(
            e_val,
            AttemptRecord("k1", passed=True, peeked=True, mutants_killed=3, mutants_total=3),
        )
    assert e_val == Fraction(1, 1), "Peeked passes must award zero mastery credit"
    assert is_mastered_e_value(e_val) is False

    # Failing after peeking still penalizes e_val strictly (< 1)
    e_fail = update_e_value(Fraction(1, 1), AttemptRecord("k1", passed=False, peeked=True))
    assert e_fail == Fraction(2, 5)
    assert e_fail < Fraction(1, 1)


def test_e_value_unkilled_mutant_zero_credit_cap() -> None:
    e_val = Fraction(1, 1)
    e_unkilled = update_e_value(
        e_val,
        AttemptRecord("k1", passed=True, peeked=False, mutants_killed=1, mutants_total=2),
    )
    assert e_unkilled == Fraction(1, 1)
    e_zero_total = update_e_value(
        e_val,
        AttemptRecord("k1", passed=True, peeked=False, mutants_killed=0, mutants_total=0),
    )
    assert e_zero_total == Fraction(1, 1)


def test_zpdes_scheduler_non_starvation_over_repeated_rounds() -> None:
    items = [
        KnowledgeItem("a-landlock", (), "ACADEMY_OPEN", "proofdojo", difficulty_weight=1),
        KnowledgeItem("b-frost", (), "ACADEMY_OPEN", "proofdojo", difficulty_weight=2),
        KnowledgeItem("c-mls", (), "ACADEMY_OPEN", "proofdojo", difficulty_weight=3),
        KnowledgeItem("d-ebpf", (), "ACADEMY_OPEN", "proofdojo", difficulty_weight=4),
    ]
    # Give a-landlock strong learning progress (fail -> pass) while others stall
    history: list[AttemptRecord] = [
        AttemptRecord("a-landlock", passed=False),
        AttemptRecord("a-landlock", passed=True),
        AttemptRecord("b-frost", passed=False),
        AttemptRecord("b-frost", passed=False),
    ]
    visited: set[str] = set()
    for _ in range(20):
        sched = schedule_zpdes_next(items, mastered_ids=set(), history_attempts=history)
        nxt = sched["next_item_id"]
        assert nxt is not None
        visited.add(nxt)
        # Every outer-fringe candidate must have strictly positive exact rational weight
        for cand in sched["candidates"]:
            assert Fraction(cand["weight_num"], cand["weight_den"]) > Fraction(0)
        # Simulate learner passing only on a-landlock and stalling on others
        history.append(AttemptRecord(nxt, passed=(nxt == "a-landlock")))

    expected_ids = {it.item_id for it in items}
    assert visited == expected_ids, f"ZPDES starved items: {expected_ids - visited}"


def test_zpdes_scheduler_deterministic_and_blocks_holdout_embargo() -> None:
    items = [
        KnowledgeItem("open-b", (), "ACADEMY_OPEN", "proofdojo", difficulty_weight=2),
        KnowledgeItem("open-a", (), "ACADEMY_OPEN", "proofdojo", difficulty_weight=1),
        KnowledgeItem("holdout-item", (), "HOLDOUT_EVAL", "proofdojo", difficulty_weight=1),
        KnowledgeItem("priv-holdout", (), "PRIVATE_HOLDOUT", "proofdojo", difficulty_weight=1),
        KnowledgeItem("embargo-item", (), "ACADEMY_OPEN", "biscuit-codecert", difficulty_weight=1),
        KnowledgeItem("embargo-rbpf", (), "ACADEMY_OPEN", "rbpf-codecert", difficulty_weight=1),
    ]
    s1 = schedule_zpdes_next(items, mastered_ids=set(), history_attempts=[])
    s2 = schedule_zpdes_next(list(reversed(items)), mastered_ids=set(), history_attempts=[])
    assert s1 == s2, "ZPDES schedule must be permutation-invariant and deterministic"
    assert s1["outer_fringe_ids"] == ["open-a", "open-b"]
    assert s1["next_item_id"] == "open-a"
    blocked_ids = {row["item_id"] for row in s1["firewall_blocked"]}
    assert blocked_ids == {"holdout-item", "priv-holdout", "embargo-item", "embargo-rbpf"}


# ---------------------------------------------------------------------------
# 5. Lakatos-Synth Exact-Integer L1=1 Contrastive Counterexample Grader Tests
# ---------------------------------------------------------------------------


def test_lakatos_contrastive_exact_l1_boundary_false_positive() -> None:
    # Ground truth: x + y <= 10; learner's candidate: x + y <= 11
    def truth(pt: tuple[int, ...]) -> bool:
        return pt[0] + pt[1] <= 10

    def candidate(pt: tuple[int, ...]) -> bool:
        return pt[0] + pt[1] <= 11

    res = grade_lakatos_contrastive(candidate, truth, (6, 5))
    assert res["is_counterexample"] is True
    assert res["matched_boundary"] is True
    assert res["l1_distance"] == 1
    assert res["leaks_proof_term"] is False
    nbr = tuple(res["contrastive_neighbor"])
    assert sum(abs(a - b) for a, b in zip((6, 5), nbr, strict=True)) == 1
    assert candidate(nbr) == truth(nbr)
    assert res["changed_coordinate"] in (0, 1)
    assert res["delta"] == -1
    assert "false positive" in res["diagnostic_hint"]
    assert "pt[0] + pt[1] <= 10" not in res["diagnostic_hint"]


def test_lakatos_contrastive_exact_l1_boundary_false_negative_with_bounds() -> None:
    # Ground truth: 2*x <= y; learner's candidate: 2*x < y (off-by-one strict inequality)
    def truth(pt: tuple[int, ...]) -> bool:
        return 2 * pt[0] <= pt[1]

    def candidate(pt: tuple[int, ...]) -> bool:
        return 2 * pt[0] < pt[1]

    # With x in [3, 10], (4, 6) crosses the ground-truth spec boundary (8 <= 6 is False)
    res_x = grade_lakatos_contrastive(
        candidate, truth, (3, 6), domain_bounds=((3, 10), (0, 10))
    )
    assert res_x["is_counterexample"] is True
    assert res_x["matched_boundary"] is True
    assert res_x["l1_distance"] == 1
    assert res_x["contrastive_neighbor"] == [4, 6]
    assert res_x["changed_coordinate"] == 0
    assert res_x["delta"] == 1
    assert "false negative" in res_x["diagnostic_hint"]

    # Pinning x in [3, 3] and y in [6, 10] forces the only L1=1 neighbor to be (3, 7)
    res_y = grade_lakatos_contrastive(
        candidate, truth, (3, 6), domain_bounds=((3, 3), (6, 10))
    )
    assert res_y["is_counterexample"] is True
    assert res_y["matched_boundary"] is True
    assert res_y["l1_distance"] == 1
    assert res_y["contrastive_neighbor"] == [3, 7]
    assert res_y["changed_coordinate"] == 1
    assert res_y["delta"] == 1
    assert "false negative" in res_y["diagnostic_hint"]


def test_lakatos_contrastive_handles_non_counterexample_and_interior_witness() -> None:
    def truth(pt: tuple[int, ...]) -> bool:
        return pt[0] <= 5

    def candidate(pt: tuple[int, ...]) -> bool:
        return pt[0] <= 10

    ok_res = grade_lakatos_contrastive(candidate, truth, (4,))
    assert ok_res["is_counterexample"] is False
    assert ok_res["matched_boundary"] is False
    assert ok_res["l1_distance"] == 0

    interior_res = grade_lakatos_contrastive(candidate, truth, (8,))
    assert interior_res["is_counterexample"] is True
    assert interior_res["matched_boundary"] is False
    assert interior_res["contrastive_neighbor"] is None


# ---------------------------------------------------------------------------
# 6. CLI Round-Trip & Backwards Compatibility Tests
# ---------------------------------------------------------------------------


def test_cli_emit_and_verify_keywi_roundtrip_and_tamper_fail(tmp_path: Path, capsys) -> None:
    rcpt = _sample_receipt()
    rcpt_path = tmp_path / "mastery.json"
    svg_path = tmp_path / "stamp.svg"
    rcpt_path.write_text(json.dumps(rcpt, indent=2) + "\n", encoding="utf-8", newline="\n")

    assert cli_main(["emit-keywi", "--file", str(rcpt_path), "--out", str(svg_path)]) == 0
    svg_raw = svg_path.read_bytes()
    assert b"\r" not in svg_raw

    # Also test stdout determinism
    assert cli_main(["emit-keywi", "--json", json.dumps(rcpt)]) == 0
    stdout_svg = capsys.readouterr().out
    assert stdout_svg == svg_raw.decode("utf-8")

    # Verify via CLI with expected receipt
    assert (
        cli_main(
            [
                "verify-keywi",
                "--svg-file",
                str(svg_path),
                "--receipt-file",
                str(rcpt_path),
            ]
        )
        == 0
    )
    ver_ok = json.loads(capsys.readouterr().out)
    assert ver_ok["valid"] is True
    assert ver_ok["receipt_matched"] is True

    # Tampered SVG fails closed with exit code 1
    bad_svg = svg_path.read_text(encoding="utf-8").replace("2 PASS", "9 PASS", 1)
    assert cli_main(["verify-keywi", "--svg", bad_svg]) == 1
    ver_bad = json.loads(capsys.readouterr().out)
    assert ver_bad["valid"] is False

    # Embargoed receipt rejected by emit-keywi with exit code 1
    bad_rcpt = dict(rcpt, repo="quinn-codecert")
    assert cli_main(["emit-keywi", "--json", json.dumps(bad_rcpt)]) == 1
    capsys.readouterr()


def test_cli_schedule_zpd_deterministic_and_firewall_audit(capsys) -> None:
    payload = {
        "items": [
            {"item_id": "item-1", "prerequisites": [], "split": "ACADEMY_OPEN", "repo": "proofdojo"},
            {"item_id": "item-2", "prerequisites": ["item-1"], "split": "ACADEMY_OPEN", "repo": "proofdojo"},
            {"item_id": "item-holdout", "prerequisites": [], "split": "HOLDOUT_EVAL", "repo": "proofdojo"},
            {"item_id": "item-embargo", "prerequisites": [], "split": "ACADEMY_OPEN", "repo": "nostr-codecert"},
            {"item_id": "item-nosplit", "prerequisites": [], "repo": "proofdojo"},
        ],
        "mastered": [],
        "attempts": [
            {"item_id": "item-1", "passed": True, "peeked": True, "mutants_killed": 1, "mutants_total": 1}
        ],
        "alpha_num": 1,
        "alpha_den": 20,
    }
    assert cli_main(["schedule-zpd", "--json", json.dumps(payload)]) == 0
    out = json.loads(capsys.readouterr().out)
    assert out["outer_fringe_ids"] == ["item-1"]
    assert out["next_item_id"] == "item-1"
    assert out["e_values"]["item-1"] == "1"  # peeked pass -> zero mastery credit
    blocked = {row["item_id"] for row in out["firewall_blocked"]}
    assert blocked == {"item-holdout", "item-embargo", "item-nosplit"}


def test_cli_schedule_zpd_empty_and_omitted_attempts(capsys) -> None:
    base_items = [
        {"item_id": "open-1", "prerequisites": [], "split": "ACADEMY_OPEN", "repo": "proofdojo"},
        {"item_id": "bad-holdout", "prerequisites": [], "split": "HOLDOUT_EVAL", "repo": "proofdojo"},
        {"item_id": "bad-quinn", "prerequisites": [], "split": "ACADEMY_OPEN", "repo": "quinn-codecert"},
    ]

    # Case 1: explicit empty attempts list (fresh learner)
    assert (
        cli_main(
            [
                "schedule-zpd",
                "--json",
                json.dumps({"items": base_items, "mastered": [], "attempts": []}),
            ]
        )
        == 0
    )
    out_empty = json.loads(capsys.readouterr().out)
    assert out_empty["outer_fringe_ids"] == ["open-1"]
    assert out_empty["next_item_id"] == "open-1"
    assert out_empty["e_values"]["open-1"] == "1"
    assert {r["item_id"] for r in out_empty["firewall_blocked"]} == {"bad-holdout", "bad-quinn"}

    # Case 2: omitted attempts and mastered keys
    assert cli_main(["schedule-zpd", "--json", json.dumps({"items": base_items})]) == 0
    out_omitted = json.loads(capsys.readouterr().out)
    assert out_omitted == out_empty

    # Case 3: malformed non-list attempts / mastered fail closed
    assert (
        cli_main(
            [
                "schedule-zpd",
                "--json",
                json.dumps({"items": base_items, "attempts": "not-a-list"}),
            ]
        )
        == 1
    )
    capsys.readouterr()
    assert (
        cli_main(
            [
                "schedule-zpd",
                "--json",
                json.dumps({"items": base_items, "mastered": "not-a-list"}),
            ]
        )
        == 1
    )
    capsys.readouterr()


def test_cli_backwards_compatibility_existing_subcommands_intact(capsys) -> None:
    assert cli_main(["curriculum", "--mastered", "1", "--retention-bps", "9000"]) == 0
    cur = json.loads(capsys.readouterr().out)
    assert [x["slug"] for x in cur["zpd_frontier"]] == ["os-landlock", "crypto-frost"]

    assert cli_main(["lab", "os-landlock", "--demo-exploit"]) == 0
    lab = json.loads(capsys.readouterr().out)
    assert lab["exploit_demo"]["bug_caught"] is True
