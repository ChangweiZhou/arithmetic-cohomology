#!/usr/bin/env python3
"""Frozen-source focused Lean/kernel gate for the cusp stress equations."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

seen = set()
def visit(module):
    path = ROOT / (module.replace('.', '/') + '.lean')
    if not path.exists() or path in seen:
        return
    seen.add(path)
    for dependency in re.findall(r'(?m)^(?:public )?import\s+(RequestProject\.[\w.]+)', path.read_text()):
        visit(dependency)

modules = ['RequestProject.Parshin.CuspStress.Audit']
for module in modules:
    visit(module)
config = [ROOT / name for name in ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain',
                                        'scripts/check_cusp_stress.py', 'scripts/check_source.py']]
config.extend(ROOT / 'docs/Parshin/sources/cusp_stress_20261011' / x for x in ['verify_geometry.py', 'geometry.json', 'search_sixth_power.py', 'search.json', 'GEOMETRIC_AUDIT.txt', 'ARITHMETIC_AUDIT.txt'])
compiler = Path('/Users/pencilbard/.elan/toolchains/leanprover--lean4---v4.28.0/bin')
sysroot = ROOT / '.verification/fixed-model-build/toolchain'
compilers = [compiler / 'lean', sysroot / 'bin/lean',
             Path('/private/tmp/parshin-sparkie-merge-prep/compile-runtime/lean')]
files = sorted(seen) + config + compilers
before = {str(path): sha(path) for path in files}
search = json.loads((ROOT / 'docs/Parshin/sources/cusp_stress_20261011/search.json').read_text())
from math import gcd
rows = search['rows']
assert len(rows) == search['completed_attempts'] == search['attempt_cap'] == 256
admissions = 0
for row in rows:
    p, m = row['prime'], int(row['parameter'])
    assert p >= 5 and all(p % q for q in range(2, int(p**0.5) + 1))
    value = 432*m**4-1
    assert value == int(row['value']) and m % 6 == 1 and gcd(value,m) == 1
    k = 0; remainder = value
    while remainder % p == 0:
        remainder //= p; k += 1
    assert k == row['actual_depth'] and k >= row['prescribed_depth']
    Z, A = int(row['sixth_root_factor']), int(row['remaining_cofactor'])
    assert Z == p**(k//6) and value == A*Z**6 and A > 0
    admitted = A**300 <= value**37
    assert admitted == row['cofactor_gate']
    admissions += admitted
assert admissions == search['admitted_count']
assert search['script_sha256'] == sha(ROOT / 'docs/Parshin/sources/cusp_stress_20261011/search_sixth_power.py')
spec = importlib.util.spec_from_file_location('source_guard', ROOT / 'scripts/check_source.py')
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)
findings = []
for path in sorted(seen):
    masked = guard.mask_comments_and_strings(path.read_text())
    findings += [{'path': str(path.relative_to(ROOT)), 'token': match.group()}
                 for match in guard.FORBIDDEN.finditer(masked)]
if findings:
    raise RuntimeError(findings)
env = os.environ.copy()
env.update(LAKE_OVERRIDE_LEAN='true', LEAN_SYSROOT=str(sysroot), LEAN_NUM_THREADS='1')
command = [str(compiler / 'lake'), '--no-cache', 'build', *modules]
result = subprocess.run(command, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
log = ROOT / 'docs/Parshin/CUSP_STRESS_2026-10-11.focused-check.txt'
log.write_bytes(result.stdout)
after = {str(path): sha(path) for path in files}
stable = before == after
passed = result.returncode == 0 and stable and all(
    marker.encode() in result.stdout for marker in ['CUSP_STRESS_KERNEL_PASSED'])
receipt = {
    'passed': passed, 'search_rows_exactly_rechecked': len(rows), 'cofactor_admissions': admissions, 'command': command, 'returncode': result.returncode,
    'source_closure_count': len(seen), 'source_scan_findings': findings,
    'inputs_unchanged': stable, 'input_sha256': before, 'log_sha256': sha(log),
    'git_head': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
    'scope': 'Actual cusp-pencil algebra, conic branch separability, projective Jacobian classification, centered Taylor and normalization identities, smooth infinity Jacobian exclusion, birational attaching-node identity and derivative. Arithmetic stress argument uses identified standard geometric theorems outside Lean; full thickness plus field term remains unresolved without an admitted low-weighted-different sequence.'
}
(ROOT / 'docs/Parshin/CUSP_STRESS_2026-10-11.verification.json').write_text(
    json.dumps(receipt, indent=2) + '\n')
for line in result.stdout.decode().splitlines():
    if 'CUSP_STRESS' in line or line.startswith('error:') or 'Build completed' in line:
        print(line)
print(json.dumps({key: value for key, value in receipt.items() if key != 'input_sha256'}, indent=2))
sys.exit(0 if passed else 1)
