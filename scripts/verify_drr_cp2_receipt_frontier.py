#!/usr/bin/env python3
"""Check exact, historical Lean receipts against the *current* CP2 sources.

This verifies provenance of formerly kernel-checked sources; it NEVER
compiles Lean or certifies newly added declarations. Run from repo checkout:
    python3 scripts/verify_drr_cp2_receipt_frontier.py
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys

CONFIGS = ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json')
ALLOWED_AXIOMS = frozenset({'propext', 'Quot.sound', 'Classical.choice'})

# Existing independently published receipts whose Lean audit reported success.
RECEIPTS = {
    'continuation': 'docs/DRR_MUMFORD_GEOMETRIC_CONTINUATION_2026-10-09.verification.json',
    'assembly': 'docs/DRR_MUMFORD_GEOMETRIC_ASSEMBLY_2026-10-09.verification.json',
    'comparison': 'docs/DRR_MUMFORD_GEOMETRIC_COMPARISON_2026-10-09.verification.json',
}

# Minimal sources on the actual path into the new plane equation-unit proofs.
FOUNDATIONS = {
    'RequestProject/Mumford/NodeCotangentDefect.lean': 'continuation',
    'RequestProject/Mumford/PlaneResidueNaturality.lean': 'continuation',
    'RequestProject/Mumford/PrincipalConormalFrame.lean': 'assembly',
    'RequestProject/Mumford/PlaneAdjunctionIsomorphism.lean': 'assembly',
    'RequestProject/Mumford/PlaneAdjunctionBaseChange.lean': 'comparison',
    'RequestProject/Mumford/PlaneSmoothResidue.lean': 'continuation',
}

PLANE_STAGES = (
    'RequestProject.Mumford.PrincipalConormalUnit',
    'RequestProject.Mumford.PrincipalConormalNormalDualUnit',
    'RequestProject.Mumford.PlaneEquationUnitAdjunction',
    'RequestProject.Mumford.PlanePresentationUnitComparison',
    'RequestProject.Mumford.PlaneSeparateAdjunctionTransport',
    'RequestProject.Mumford.PlaneSeparateAdjunctionTensor',
    'RequestProject.Mumford.PlaneSeparateAdjunctionTensorEquiv',
)


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def evaluate(root: Path) -> dict:
    """Fail closed if any old receipt, its config, or its checked source changed."""
    root = root.resolve()
    errors: list[str] = []
    receipts: dict[str, dict] = {}
    for key, relative in RECEIPTS.items():
        path = root / relative
        try:
            receipt = json.loads(path.read_text())
            if not (receipt.get('passed') is True
                    and receipt.get('source_config_compiler_hashes_unchanged') is True
                    and receipt.get('kernel_audit', {}).get('all_new_declarations_kernel_checked') is True):
                errors.append(f'{relative}: historical kernel receipt does not report full success')
            axioms = receipt.get('kernel_audit', {}).get('axioms')
            if not isinstance(axioms, str) or not axioms.startswith('[') or not axioms.endswith(']'):
                errors.append(f'{relative}: no recognizable axioms list')
            else:
                listed = {v.strip() for v in axioms[1:-1].split(',') if v.strip()}
                if listed - ALLOWED_AXIOMS:
                    errors.append(f'{relative}: nonstandard axioms: {sorted(listed - ALLOWED_AXIOMS)}')
            for name in CONFIGS:
                expected = receipt.get('config_hashes', {}).get(name)
                file = root / name
                if not isinstance(expected, str) or not file.is_file() or digest(file) != expected:
                    errors.append(f'{relative}: configuration mismatch or missing {name}')
            receipts[key] = receipt
        except (OSError, ValueError, TypeError) as exc:
            errors.append(f'{relative}: {type(exc).__name__}: {exc}')

    matched = []
    for path, category in FOUNDATIONS.items():
        expected = receipts.get(category, {}).get('local_import_closure_hashes', {}).get(path)
        file = root / path
        if not isinstance(expected, str) or not file.is_file():
            errors.append(f'{path}: absent from historical checked import closure or working copy')
            continue
        observed = digest(file)
        if observed != expected:
            errors.append(f'{path}: content differs from historical kernel-checked SHA256')
        else:
            matched.append({'path': path, 'sha256': observed, 'receipt': RECEIPTS[category]})

    # Only the listed existing receipts can justify a checked-source claim.
    # No source under PLANE_STAGES occurs in them. NEVER promote a dry run,
    # synthetic test, or algebraic Python regression to a Lean certificate.
    stage_state = []
    for name in PLANE_STAGES:
        path = name.replace('.', '/') + '.lean'
        present = (root / path).is_file()
        if not present:
            errors.append(f'{path}: missing plane module')
        covered = any(name in r.get('kernel_audit', {}).get('module_counts', {})
                      and path in r.get('local_import_closure_hashes', {})
                      and (root / path).is_file()
                      and digest(root / path) == r['local_import_closure_hashes'][path]
                      for r in receipts.values())
        stage_state.append({'module': name, 'present': present,
                            'historical_kernel_receipt_match': covered})

    first_unverified = next((r['module'] for r in stage_state
                             if not r['historical_kernel_receipt_match']), None)
    return {
        'gate': 'historical_drr_cp2_kernel_receipt_frontier',
        'receipt_validation_passed': not errors,
        'receipts_checked': len(receipts),
        'exact_source_matches': sorted(matched, key=lambda e: e['path']),
        'plane_stages': stage_state,
        'first_unverified_plane_module': first_unverified,
        'new_lean_kernel_build_executed': False,
        'new_plane_modules_kernel_verified_by_this_gate': 0,
        'errors': errors,
        'meaning': 'Historical source/config SHA256 matches only; no new Lean compilation',
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--root', type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument('--output', type=Path, help='Optional path for the machine-readable receipt')
    args = ap.parse_args()
    result = evaluate(args.root)
    value = json.dumps(result, indent=2, sort_keys=True) + '\n'
    print(value, end='')
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(value)
    return 0 if result['receipt_validation_passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
