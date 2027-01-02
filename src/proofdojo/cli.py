"""ProofDojo Command-Line Interface — Interactive 6-Pillar Trust & Mastery Dojo."""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

from proofdojo.ctl_keywi import emit_keywi_mastery_stamp, verify_keywi_mastery_stamp
from proofdojo.engine import (
    CURRICULUM_DAG,
    LAB_ALIASES,
    LAB_REGISTRY,
    LearnerState,
    compute_zpd_frontier,
    run_lab_exploit_demo,
    verify_golden_parity,
    verify_mastery_receipt,
)
from proofdojo.horizon_pedagogy import (
    AttemptRecord,
    KnowledgeItem,
    load_embargoed_repos,
    schedule_zpdes_next,
)


def _cmd_curriculum(args: argparse.Namespace) -> int:
    mastered = tuple(int(x) for x in args.mastered.split(",") if x.strip())
    ret_map = {lid: args.retention_bps for lid in mastered}
    state = LearnerState(mastered=mastered, retention_bps=ret_map)
    frontier = compute_zpd_frontier(state, CURRICULUM_DAG)
    payload = {
        "mastered": list(mastered),
        "retention_bps": ret_map,
        "curriculum_count": len(CURRICULUM_DAG),
        "zpd_frontier": [
            {"id": n.id, "slug": n.slug, "pillar": n.pillar, "title": n.title} for n in frontier
        ],
    }
    print(json.dumps(payload, indent=2))
    return 0


def _cmd_lab(args: argparse.Namespace) -> int:
    slug = LAB_ALIASES.get(args.slug, args.slug)
    if slug not in LAB_REGISTRY:
        print(f"ERROR: unknown lab '{args.slug}'. Choose from: {sorted(LAB_REGISTRY)}", file=sys.stderr)
        return 2
    lab = LAB_REGISTRY[slug]
    out: dict[str, object] = {
        "slug": lab.slug,
        "pillar": lab.pillar,
        "title": lab.title,
        "lean_module": lab.lean_module,
        "bug_id": lab.bug_id,
        "vulnerability": lab.vulnerability_summary,
    }
    if args.demo_exploit:
        out["exploit_demo"] = run_lab_exploit_demo(slug)
    print(json.dumps(out, indent=2))
    return 0


def _cmd_verify_parity(args: argparse.Namespace) -> int:
    gpath = Path(args.golden) if args.golden else None
    report = verify_golden_parity(gpath)
    print(json.dumps(report, indent=2))
    if not report["passed"]:
        print(
            f"FAIL_PARITY_MISMATCH: {report['mismatch_count']} mismatch(es) in {report['golden_path']}",
            file=sys.stderr,
        )
        return 1
    return 0


def _cmd_verify_receipt(args: argparse.Namespace) -> int:
    if args.file:
        raw = Path(args.file).read_text(encoding="utf-8")
    elif args.json_str is not None:
        raw = args.json_str
    else:
        raw = sys.stdin.read()
    try:
        parsed = json.loads(raw)
    except json.JSONDecodeError as exc:
        report = {"valid": False, "errors": [f"Malformed JSON: {exc}"]}
        print(json.dumps(report, indent=2))
        return 1
    report = verify_mastery_receipt(parsed)
    print(json.dumps(report, indent=2))
    return 0 if report["valid"] else 1


def _read_text_arg(file_path: str | None, inline_str: str | None) -> str:
    if file_path:
        return Path(file_path).read_text(encoding="utf-8")
    if inline_str is not None:
        return inline_str
    return sys.stdin.read()


def _cmd_emit_keywi(args: argparse.Namespace) -> int:
    try:
        raw = _read_text_arg(args.file, args.json_str)
        parsed = json.loads(raw)
        embargoed = load_embargoed_repos(Path(args.ledger) if args.ledger else None)
        svg = emit_keywi_mastery_stamp(parsed, embargoed_repos=embargoed)
    except (OSError, json.JSONDecodeError, TypeError, ValueError) as exc:
        print(json.dumps({"ok": False, "error": str(exc)}, indent=2, sort_keys=True), file=sys.stderr)
        return 1

    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(svg, encoding="utf-8", newline="\n")
    else:
        sys.stdout.write(svg)
    return 0


def _cmd_verify_keywi(args: argparse.Namespace) -> int:
    try:
        svg_text = _read_text_arg(args.svg_file, args.svg)
    except OSError as exc:
        report: dict[str, Any] = {"valid": False, "errors": [f"Failed to read SVG: {exc}"]}
        print(json.dumps(report, indent=2, sort_keys=True))
        return 1

    expected_receipt: dict[str, Any] | None = None
    if args.receipt_file or args.receipt_json is not None:
        try:
            rcpt_raw = _read_text_arg(args.receipt_file, args.receipt_json)
            parsed_rcpt = json.loads(rcpt_raw)
            if not isinstance(parsed_rcpt, dict):
                raise TypeError("Expected receipt must be a JSON object")
            expected_receipt = parsed_rcpt
        except (OSError, json.JSONDecodeError, TypeError, ValueError) as exc:
            report = {"valid": False, "errors": [f"Malformed expected receipt: {exc}"]}
            print(json.dumps(report, indent=2, sort_keys=True))
            return 1

    embargoed = load_embargoed_repos(Path(args.ledger) if args.ledger else None)
    report = verify_keywi_mastery_stamp(
        svg_text,
        expected_receipt=expected_receipt,
        embargoed_repos=embargoed,
    )
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["valid"] else 1


def _cmd_schedule_zpd(args: argparse.Namespace) -> int:
    try:
        raw = _read_text_arg(args.file, args.json_str)
        data = json.loads(raw)
        if not isinstance(data, dict):
            raise TypeError("schedule-zpd input must be a JSON object")

        raw_items = data.get("items")
        if not isinstance(raw_items, list):
            raise TypeError("'items' must be a list of knowledge-item objects")
        items: list[KnowledgeItem] = []
        for idx, row in enumerate(raw_items):
            if not isinstance(row, dict):
                raise TypeError(f"items[{idx}] must be a JSON object")
            item_id = str(row.get("item_id") or "").strip()
            if not item_id:
                raise ValueError(f"items[{idx}] missing item_id")
            prereqs = tuple(str(p) for p in (row.get("prerequisites") or ()))
            # Fail-closed: preserve missing/null split as "" so firewall rejects it.
            split_val = row.get("split")
            split = str(split_val) if isinstance(split_val, str) else ""
            repo = str(row.get("repo") or row.get("source_repo") or "proofdojo")
            diff_w = int(row.get("difficulty_weight", 1))
            tags = tuple(str(t) for t in (row.get("tags") or ()))
            items.append(
                KnowledgeItem(
                    item_id=item_id,
                    prerequisites=prereqs,
                    split=split,
                    repo=repo,
                    difficulty_weight=diff_w,
                    tags=tags,
                )
            )

        raw_mastered = data.get("mastered")
        if raw_mastered is None:
            raw_mastered = []
        if not isinstance(raw_mastered, list):
            raise TypeError("'mastered' must be a list of item IDs")
        mastered = {str(m) for m in raw_mastered}

        raw_attempts = data.get("attempts")
        if raw_attempts is None:
            raw_attempts = []
        if not isinstance(raw_attempts, list):
            raise TypeError("'attempts' must be a list of attempt objects")
        attempts: list[AttemptRecord] = []
        for idx, row in enumerate(raw_attempts):
            if not isinstance(row, dict):
                raise TypeError(f"attempts[{idx}] must be a JSON object")
            attempts.append(
                AttemptRecord(
                    item_id=str(row["item_id"]),
                    passed=bool(row["passed"]),
                    peeked=bool(row.get("peeked", False)),
                    mutants_killed=int(row.get("mutants_killed", 1)),
                    mutants_total=int(row.get("mutants_total", 1)),
                )
            )

        alpha_num = int(data.get("alpha_num", 1))
        alpha_den = int(data.get("alpha_den", 20))
        floor_num = int(data.get("exploration_floor_num", 1))
        floor_den = int(data.get("exploration_floor_den", 10))
        embargoed = load_embargoed_repos(Path(args.ledger) if args.ledger else None)

        report = schedule_zpdes_next(
            items,
            mastered_ids=mastered,
            history_attempts=attempts,
            exploration_floor=Fraction(floor_num, floor_den),
            alpha=Fraction(alpha_num, alpha_den),
            embargoed_repos=embargoed,
        )
    except (OSError, KeyError, TypeError, ValueError, ZeroDivisionError, json.JSONDecodeError) as exc:
        print(json.dumps({"ok": False, "error": str(exc)}, indent=2, sort_keys=True), file=sys.stderr)
        return 1

    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofdojo",
        description="ProofDojo: Machine-verified 6-pillar Teaching & Learning security lab CLI.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_cur = sub.add_parser("curriculum", help="Show 6-pillar DAG and learner ZPD frontier.")
    p_cur.add_argument("--mastered", default="", help="Comma-separated mastered lesson IDs.")
    p_cur.add_argument("--retention-bps", type=int, default=9000, help="Retention in bps [0..10000].")
    p_cur.set_defaults(func=_cmd_curriculum)

    p_lab = sub.add_parser("lab", help="Inspect or run a verified mission-pillar BugInjection lab.")
    p_lab.add_argument("slug", choices=sorted(set(LAB_REGISTRY.keys()) | set(LAB_ALIASES.keys())))
    p_lab.add_argument("--demo-exploit", action="store_true", help="Run clean-vs-buggy witness.")
    p_lab.set_defaults(func=_cmd_lab)

    p_par = sub.add_parser("verify-parity", help="Run C3/A Diffo parity check vs Lean golden vectors.")
    p_par.add_argument("--golden", default=None, help="Optional path to golden_vectors.json.")
    p_par.set_defaults(func=_cmd_verify_parity)

    p_rcpt = sub.add_parser(
        "verify-receipt",
        help="Verify an offline portable cryptographic ProofDojo mastery receipt JSON.",
    )
    p_rcpt.add_argument("--file", default=None, help="Path to mastery receipt JSON file.")
    p_rcpt.add_argument("--json", dest="json_str", default=None, help="Inline mastery receipt JSON string.")
    p_rcpt.set_defaults(func=_cmd_verify_receipt)

    p_emit = sub.add_parser(
        "emit-keywi",
        help="Emit a deterministic, zero-CDN KeyWi optical proof stamp SVG from a mastery receipt.",
    )
    p_emit.add_argument("--file", default=None, help="Path to mastery receipt JSON file.")
    p_emit.add_argument("--json", dest="json_str", default=None, help="Inline mastery receipt JSON string.")
    p_emit.add_argument("--out", default=None, help="Optional output path for LF-only KeyWi SVG.")
    p_emit.add_argument("--ledger", default=None, help="Optional Wall-W4 freeze ledger JSON path.")
    p_emit.set_defaults(func=_cmd_emit_keywi)

    p_vkw = sub.add_parser(
        "verify-keywi",
        help="Fail-closed verifier for ProofDojo KeyWi optical mastery stamp SVGs.",
    )
    p_vkw.add_argument("--svg-file", default=None, help="Path to KeyWi SVG file.")
    p_vkw.add_argument("--svg", default=None, help="Inline KeyWi SVG string.")
    p_vkw.add_argument("--receipt-file", default=None, help="Optional expected mastery receipt JSON file.")
    p_vkw.add_argument("--receipt-json", default=None, help="Optional inline expected receipt JSON.")
    p_vkw.add_argument("--ledger", default=None, help="Optional Wall-W4 freeze ledger JSON path.")
    p_vkw.set_defaults(func=_cmd_verify_keywi)

    p_zpd = sub.add_parser(
        "schedule-zpd",
        help="Run KST outer-fringe + non-starving ZPDES + exact-rational e-value scheduler.",
    )
    p_zpd.add_argument("--file", default=None, help="Path to ZPD scheduling request JSON file.")
    p_zpd.add_argument("--json", dest="json_str", default=None, help="Inline ZPD request JSON string.")
    p_zpd.add_argument("--ledger", default=None, help="Optional Wall-W4 freeze ledger JSON path.")
    p_zpd.set_defaults(func=_cmd_schedule_zpd)

    ns = parser.parse_args(argv)
    return int(ns.func(ns))


if __name__ == "__main__":
    sys.exit(main())
