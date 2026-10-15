#!/usr/bin/env python3
"""Reproduce this iteration's exact checks; no network or external services.

The programs intentionally do not compute full BMY scores. A positive
costed expression based on partial factorization is NOT an admission.
"""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SCRIPTS = [
    'check_modular_bridge.py',
    'check_inertia_account.py',
    'check_power_streams.py',
    'small_power_candidates.py',
    'check_small_stress.py',
]
OUTPUTS = [
    'modular_bridge_results.json',
    'inertia_account_results.json',
    'power_stream_results.json',
    'small_candidates.json',
    'small_stress_results.json',
]

def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

if __name__ == '__main__':
    manifest_file = ROOT / 'MANIFEST.json'
    if manifest_file.exists():
        for name, wanted in json.loads(manifest_file.read_text()).items():
            if digest(ROOT / name) != wanted:
                raise RuntimeError(f'Input/output hash mismatch before execution: {name}')
    before = {name: digest(ROOT / name) for name in OUTPUTS}
    for script in SCRIPTS:
        completed = subprocess.run(
            [sys.executable, '-B', str(ROOT / script)], cwd=ROOT,
            check=True, text=True, capture_output=True, timeout=300,
        )
        print(script + ': PASS', flush=True)
    after = {name: digest(ROOT / name) for name in OUTPUTS}
    if before != after:
        raise RuntimeError('Regenerated outputs differ; check the documented dependency versions.')
    datasets = [json.loads((ROOT / name).read_text()) for name in OUTPUTS if name != 'small_candidates.json']
    result = {
        'exact_check_groups': [len(d['checks']) for d in datasets],
        'large_power_parameters': len(datasets[2]['rows']),
        'small_costed_parameters': len(datasets[3]['rows']),
        'small_local_curve_type_certificates': sum(len(r['moduli_witness']['places']) for r in datasets[3]['rows']),
        'fixed_31_local_curve_type_certificates': len(datasets[3]['fixed_moduli_control31']['places']),
        'outputs_byte_identical': True,
        'new_lean_build': False,
        'complete_BMY_scores': 0,
    }
    print(json.dumps(result, indent=2))
