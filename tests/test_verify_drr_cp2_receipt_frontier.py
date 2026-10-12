"""Regression tests for the *historical* SHA256 provenance gate."""
from __future__ import annotations
import hashlib
import importlib.util
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import pytest

SCRIPT = Path(__file__).resolve().parents[1] / 'scripts' / 'verify_drr_cp2_receipt_frontier.py'
spec = importlib.util.spec_from_file_location('cp2_frontier', SCRIPT)
frontier = importlib.util.module_from_spec(spec)
spec.loader.exec_module(frontier)


def fake_checkout(root):
    hashes = {}
    for path in [*frontier.FOUNDATIONS, *frontier.CONFIGS,
                 *(x.replace('.', '/') + '.lean' for x in frontier.PLANE_STAGES)]:
        dest = root / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text('source: ' + path + '\n')
        hashes[path] = hashlib.sha256(dest.read_bytes()).hexdigest()
    for category, path in frontier.RECEIPTS.items():
        contents = {
            'passed': True,
            'source_config_compiler_hashes_unchanged': True,
            'kernel_audit': {'all_new_declarations_kernel_checked': True,
                             'axioms': '[propext, Quot.sound, Classical.choice]',
                             'module_counts': {'RequestProject.Mumford.Old': 3}},
            'config_hashes': {key: hashes[key] for key in frontier.CONFIGS},
            'local_import_closure_hashes': {
                p: hashes[p] for p, receipt in frontier.FOUNDATIONS.items()
                if receipt == category},
        }
        dest = root / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(json.dumps(contents))
    return root


def test_valid_receipts_do_not_promote_uncompiled_modules():
    with TemporaryDirectory() as tmp:
        result=frontier.evaluate(fake_checkout(Path(tmp)))
        assert result['receipt_validation_passed']
        assert len(result['exact_source_matches']) == 6
        assert result['first_unverified_plane_module'] == frontier.PLANE_STAGES[0]
        assert not result['new_lean_kernel_build_executed']
        assert result['new_plane_modules_kernel_verified_by_this_gate'] == 0
        assert all(not stage['historical_kernel_receipt_match'] for stage in result['plane_stages'])


def test_source_mutation_fails_closed():
    with TemporaryDirectory() as tmp:
        root=fake_checkout(Path(tmp))
        (root / 'RequestProject/Mumford/PlaneResidueNaturality.lean').write_text('changed proof\n')
        result=frontier.evaluate(root)
        assert not result['receipt_validation_passed']
        assert any('PlaneResidueNaturality' in e for e in result['errors'])


def test_manifest_mutation_fails_closed():
    with TemporaryDirectory() as tmp:
        root=fake_checkout(Path(tmp))
        (root / 'lake-manifest.json').write_text('different mathlib pin\n')
        result=frontier.evaluate(root)
        assert not result['receipt_validation_passed']
        assert any('lake-manifest.json' in e for e in result['errors'])


def test_false_kernel_receipt_rejected():
    with TemporaryDirectory() as tmp:
        root=fake_checkout(Path(tmp))
        path=root / frontier.RECEIPTS['assembly']
        x=json.loads(path.read_text())
        x['kernel_audit']['all_new_declarations_kernel_checked']=False
        path.write_text(json.dumps(x))
        result=frontier.evaluate(root)
        assert not result['receipt_validation_passed']


def test_unexpected_axiom_rejected():
    with TemporaryDirectory() as tmp:
        root=fake_checkout(Path(tmp))
        path=root / frontier.RECEIPTS['continuation']
        x=json.loads(path.read_text())
        x['kernel_audit']['axioms']='[propext, Quot.sound, Classical.choice, fake_axiom]'
        path.write_text(json.dumps(x))
        result=frontier.evaluate(root)
        assert not result['receipt_validation_passed']
        assert any('fake_axiom' in e for e in result['errors'])


def test_missing_plane_module_is_not_reported_verified():
    with TemporaryDirectory() as tmp:
        root=fake_checkout(Path(tmp))
        (root / (frontier.PLANE_STAGES[-1].replace('.', '/') + '.lean')).unlink()
        result=frontier.evaluate(root)
        assert not result['receipt_validation_passed']
        assert not result['plane_stages'][-1]['present']
        assert not result['plane_stages'][-1]['historical_kernel_receipt_match']
