#!/usr/bin/env python3
"""Frozen-source focused Lean/kernel gate for genus-three XVIII and XIX."""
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

modules = ['RequestProject.Parshin.IterationEighteen.Audit',
           'RequestProject.Parshin.IterationNineteen.Audit']
for module in modules:
    visit(module)
config = [ROOT / name for name in ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain',
                                        'scripts/check_genus3_iteration18_19.py', 'scripts/check_source.py']]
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
log = ROOT / 'docs/GENUS3_ITERATION18_19_2026-10-08.focused-check.txt'
log.write_bytes(result.stdout)
after = {str(path): sha(path) for path in files}
stable = before == after
passed = result.returncode == 0 and stable and all(
    f'GENUS3_ITERATION{number}_KERNEL_PASSED'.encode() in result.stdout for number in [18, 19])
receipt = {
    'passed': passed, 'command': command, 'returncode': result.returncode,
    'source_closure_count': len(seen), 'source_scan_findings': findings,
    'inputs_unchanged': stable, 'input_sha256': before, 'log_sha256': sha(log),
    'git_head': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
    'scope': 'Thirteen XVIII and four XIX producer modules: actual symmetric-algebra degree-two multiplication into any homogeneous quartic quotient, six complete quadratic coordinates and integral bases; actual K4 polynomial derivatives, characteristic-zero Jacobian Bezout exclusion, all-fields characteristic-seven critical support, six residual/actual localized cotangent and all-padic-lift valuation-one certificates, actual four-line incidence; all equal positive lengths K4 Poisson resistance and signed finite expressions, exact derivative integrals; explicit conditional arithmetic-ledger eliminations; old-pencil homogeneous multiplication and characteristic-two regression; actual monic principal quotient finite free flat bases; rigorous exponential/logarithmic -118 threshold; actual local Gram positivity and extension by a complementary integral measure. No projective adjunction/global section identification, actual glued regular stable projective scheme/boundary identification, true compact-Hodge arithmetic realization, instantiated arithmetic Noether, independent Faltings-delta bound, or unconditional W inequality.'
}
(ROOT / 'docs/GENUS3_ITERATION18_19_2026-10-08.verification.json').write_text(
    json.dumps(receipt, indent=2) + '\n')
for line in result.stdout.decode().splitlines():
    if 'GENUS3_ITERATION18' in line or 'GENUS3_ITERATION19' in line or line.startswith('error:') or 'Build completed' in line:
        print(line)
print(json.dumps({key: value for key, value in receipt.items() if key != 'input_sha256'}, indent=2))
sys.exit(0 if passed else 1)
