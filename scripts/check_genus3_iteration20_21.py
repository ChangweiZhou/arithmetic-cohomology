#!/usr/bin/env python3
"""Frozen-source focused Lean/kernel gate for genus-three XX and XXI."""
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

modules = ['RequestProject.Parshin.IterationTwenty.Audit',
           'RequestProject.Parshin.IterationTwentyOne.Audit']
for module in modules:
    visit(module)
config = [ROOT / name for name in ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain',
                                        'scripts/check_genus3_iteration20_21.py', 'scripts/check_source.py']]
compiler = Path('/Users/pencilbard/.elan/toolchains/leanprover--lean4---v4.28.0/bin')
sysroot = ROOT / '.verification/fixed-model-build/toolchain'
compilers = [compiler / 'lean', sysroot / 'bin/lean',
             Path('/private/tmp/parshin-sparkie-merge-prep/compile-runtime/lean')]
files = sorted(seen) + config + compilers
before = {str(path): sha(path) for path in files}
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
log = ROOT / 'docs/GENUS3_ITERATION20_21_2026-10-08.focused-check.txt'
log.write_bytes(result.stdout)
after = {str(path): sha(path) for path in files}
stable = before == after
passed = result.returncode == 0 and stable and all(
    f'GENUS3_ITERATION{number}_KERNEL_PASSED'.encode() in result.stdout for number in [20, 21])
receipt = {
    'passed': passed, 'command': command, 'returncode': result.returncode,
    'source_closure_count': len(seen), 'source_scan_findings': findings,
    'inputs_unchanged': stable, 'input_sha256': before, 'log_sha256': sha(log),
    'git_head': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
    'scope': 'Two XX and ten XXI producer modules. Conditional energy-slack elimination and bounded-remainder interior obstruction; explicit bosonization ratio/anomaly normalization; actual double-conic coordinate/Ciani matrix identities and octic integer Bezout; polynomial pderiv and Hessians of seven representative nodes, nonzero in all fields where 2 is nonzero; full critical support and characteristic-zero geometric Jacobian exclusion; actual presented degree-two module quotient, integral free coordinates and symmetric-square multiplication determinant; odd-prime factor separation and uniform raw candidate 2-adic valuation 31; genuine integral Gram scaling; proved logarithmic boundary-expression growth; composite conditional arithmetic cost bound and eventual strictness/normalized -68 limit. No actual primitive discriminant normalization, weighted projective stable scheme, completed node thickness, compact-Hodge realization, 2-adic stable lattice, actual analytic bosonization/Polyakov/divisor-continuity producer, instantiated arithmetic Noether or unconditional curve/general BMY theorem.'
}
(ROOT / 'docs/GENUS3_ITERATION20_21_2026-10-08.verification.json').write_text(
    json.dumps(receipt, indent=2) + '\n')
for line in result.stdout.decode().splitlines():
    if 'GENUS3_ITERATION20' in line or 'GENUS3_ITERATION21' in line or line.startswith('error:') or 'Build completed' in line:
        print(line)
print(json.dumps({key: value for key, value in receipt.items() if key != 'input_sha256'}, indent=2))
sys.exit(0 if passed else 1)
