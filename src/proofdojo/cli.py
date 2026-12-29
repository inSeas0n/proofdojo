"""ProofDojo Command-Line Interface — Interactive 6-Pillar Trust & Mastery Dojo."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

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

    ns = parser.parse_args(argv)
    return int(ns.func(ns))


if __name__ == "__main__":
    sys.exit(main())
