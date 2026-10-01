#!/usr/bin/env python3
"""Validate every requested #print axioms receipt in a fresh Lean audit log."""
from __future__ import annotations
import argparse
from collections import Counter
import json
import pathlib
import re
import sys
from check_source import mask_comments_and_strings

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
RECEIPT = re.compile(r"^'(.+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", re.S | re.M)

def check(source: str, log: str) -> dict:
    expected = Counter(re.findall(r"^\s*#print\s+axioms\s+([\w.']+)", mask_comments_and_strings(source), re.M))
    if not expected:
        raise ValueError('audit source requests no axiom receipts')
    observed = Counter()
    violations = []
    for match in RECEIPT.finditer(log):
        name, body = match.groups()
        observed[name] += 1
        axioms = {a.strip() for a in (body or '').split(',') if a.strip()}
        if axioms - ALLOWED:
            violations.append({'declaration': name, 'unexpected_axioms': sorted(axioms - ALLOWED)})
    missing = dict(expected - observed)
    unexpected = dict(observed - expected)
    errors = bool(re.search(r'\b(?:error:|declaration uses .sorry.)', log))
    return {'gate': 'listed_axiom_receipts', 'expected_count': sum(expected.values()),
            'observed_count': sum(observed.values()), 'missing': missing,
            'unexpected': unexpected, 'violations': violations, 'lean_errors': errors,
            'passed': not (missing or unexpected or violations or errors),
            'scope': 'Only declarations explicitly listed in the audit source.'}

def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('audit_source', type=pathlib.Path)
    parser.add_argument('audit_log', type=pathlib.Path)
    args = parser.parse_args()
    result = check(args.audit_source.read_text(), args.audit_log.read_text())
    print(json.dumps(result, indent=2))
    return 0 if result['passed'] else 1

if __name__ == '__main__':
    sys.exit(main())
