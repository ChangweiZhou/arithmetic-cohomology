#!/usr/bin/env python3
"""Record scoped PrymM3 checks after a fresh targeted build and axiom audit.

This records supplied compiler logs; it does not itself run Lean. The report
states separately what is Lean-certified and what is geometry or computation.
"""

from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess

from check_axioms import ALLOWED, check as check_axioms
from check_source import FORBIDDEN, mask_comments_and_strings
from prym_m3_graph_atlas import build_atlas
from prym_m3_graph_contractions import (
    check_saved_atlas, contraction_closure, graph_counts, maximal_trivalent_graphs,
)


ROOT = Path(__file__).resolve().parents[1]
MODULES = ROOT / "RequestProject/Parshin/PrymM3"
AUDIT = MODULES / "Audit.lean"
LOG = ROOT / "docs/Parshin/prym-m3-axioms.log"
ATLAS = ROOT / "docs/Parshin/prym-m3-graph-atlas.json"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def authored_declarations(path):
    namespaces, declarations = [], []
    for line in mask_comments_and_strings(path.read_text()).splitlines():
        if match := re.match(r"^namespace\s+([\w.]+)", line):
            namespaces.append(match[1])
        elif match := re.match(r"^end\s+([\w.]+)", line):
            if namespaces and namespaces[-1] == match[1]:
                namespaces.pop()
        elif match := re.match(r"^(def|theorem|lemma|abbrev|structure)\s+([\w']+)", line):
            declarations.append((match[1], ".".join(namespaces + [match[2]])))
    return declarations


def record(build_log, build_exit_code):
    source_files = sorted(MODULES.glob("*.lean")) + [ROOT / "RequestProject/Parshin/PrymM3.lean"]
    per_module, expected, totals, findings = {}, [], Counter(), []
    for path in source_files:
        declarations = authored_declarations(path)
        counts = Counter(kind for kind, _ in declarations)
        per_module[path.name] = dict(sorted(counts.items()))
        totals.update(counts)
        expected.extend(name for _, name in declarations)
        for kind, name in declarations:
            if kind == "structure" and name.endswith(".BoundaryGraph"):
                expected.extend(name + "." + field for field in ("mk", "source", "target", "componentGenus"))
        code = mask_comments_and_strings(path.read_text())
        for match in FORBIDDEN.finditer(code):
            findings.append({"path": str(path.relative_to(ROOT)),
                             "line": code.count("\n", 0, match.start()) + 1,
                             "token": match.group()})
    requested = re.findall(r"^\s*#print\s+axioms\s+([\w.']+)", AUDIT.read_text(), re.M)
    coverage = {
        "authored_count": sum(totals.values()),
        "additional_constructor_projection_count": 4,
        "expected_receipt_count": len(expected),
        "missing": list((Counter(expected) - Counter(requested)).elements()),
        "unexpected": list((Counter(requested) - Counter(expected)).elements()),
    }
    coverage["passed"] = not coverage["missing"] and not coverage["unexpected"]
    axioms = check_axioms(AUDIT.read_text(), LOG.read_text())
    atlas = build_atlas()
    atlas_equal = json.loads(ATLAS.read_text()) == atlas
    maximal = maximal_trivalent_graphs()
    contracted = contraction_closure(maximal)
    contraction_counts = graph_counts(contracted)
    check_saved_atlas(ATLAS, contracted, contraction_counts)
    build_text = build_log.read_text()
    build_passed = build_exit_code == 0 and "Build completed successfully" in build_text
    artifact_files = source_files + [
        ROOT / "docs/Parshin/PRYM_M3.md", LOG, ATLAS,
        ROOT / "scripts/prym_m3_graph_atlas.py", Path(__file__).resolve(),
        ROOT / "scripts/prym_m3_graph_contractions.py",
    ]
    whitespace = [str(path.relative_to(ROOT)) + ":" + str(i)
                  for path in artifact_files if path.suffix != ".log"
                  for i, line in enumerate(path.read_text().splitlines(), start=1)
                  if line != line.rstrip()]
    passed = all([build_passed, coverage["passed"], axioms["passed"],
                  not findings, atlas_equal, not whitespace])
    return {
        "recorded_at_utc": datetime.now(timezone.utc).isoformat(),
        "head_at_recording": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "public_entry": "RequestProject.Parshin.PrymM3",
        "namespace": "ArithCoh.Parshin.PrymM3",
        "passed": passed,
        "authored_declarations": dict(sorted(totals.items())),
        "per_module": per_module,
        "targeted_build": {
            "command": "lake build RequestProject.Parshin.PrymM3",
            "exit_code_supplied_by_runner": build_exit_code,
            "passed": build_passed,
            "log": str(build_log), "log_sha256": sha256(build_log),
            "scope": "Targeted package and dependencies; no full repository build claimed",
        },
        "audit_coverage": coverage,
        "fresh_axiom_audit": axioms,
        "allowed_axioms": sorted(ALLOWED),
        "source_scan": {"files_scanned": len(source_files), "passed": not findings, "findings": findings},
        "atlas": {"passed": atlas_equal, "counts": atlas["counts"],
                  "scope": "Fresh exhaustive Python enumeration and per-record verification; not Lean-certified classification"},
        "independent_contraction_check": {
            "passed": True, "maximal_trivalent_count": len(maximal), "counts": contraction_counts,
            "scope": "Different generator, exact isomorphism-class comparison and arithmetic check; trivalent-refinement completeness uses external graph theory, not Lean",
        },
        "whitespace": {"passed": not whitespace, "findings": whitespace},
        "sha256": {str(path.relative_to(ROOT)): sha256(path) for path in artifact_files},
        "proof_scope": {
            "lean": "Packet image and coordinate invariance; finite incidence selection; graph ledgers and bounds; matching-coordinate equivalences; six-column determinants and actual-coordinate surjectivity adapters",
            "paper_geometry": "Full ordinary packet surjectivity for all smooth and all compact-type stable genus-three fibers, and all irreducible one-node fibers with smooth normalization, over algebraically closed characteristic-zero fields",
            "external_inputs": ["Actual curves and line bundles", "Riemann-Roch and duality on curves", "Theta/bitangent and branch-factor section identifications", "Actual node evaluation and product coordinates", "Family construction and root-gerbe descent"],
            "not_claimed": ["All stable noncompact-type strata", "Lean construction of the moduli-stack multiplication map", "Full rank-189 boundary source extension/descent", "Uniform integral stable frames", "Characteristic two", "Any global arithmetic inequality"],
        },
        "concurrent_work": "Existing Parshin.lean, README.md and unfinished PrymTriple changes belong to another development and were not edited here",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-log", type=Path, required=True)
    parser.add_argument("--build-exit-code", type=int, required=True)
    args = parser.parse_args()
    result = record(args.build_log, args.build_exit_code)
    output = ROOT / "docs/Parshin/prym-m3-validation.json"
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"passed": result["passed"],
                      "authored_declarations": result["authored_declarations"],
                      "receipts": result["fresh_axiom_audit"]["observed_count"],
                      "atlas": result["atlas"]["counts"]}, indent=2))
    return 0 if result["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
