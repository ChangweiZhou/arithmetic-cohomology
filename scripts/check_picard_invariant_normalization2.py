#!/usr/bin/env python3
"""Frozen-source focused Lean/kernel gate for Picard invariant normalization."""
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

modules = ['RequestProject.Parshin.PicardInvariantNormalization2.Audit']
for module in modules:
    visit(module)
config = [ROOT / name for name in ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain',
                                        'scripts/check_picard_invariant_normalization2.py', 'scripts/check_source.py']]
bundle = ROOT / 'docs/Parshin/sources/picard_mu3_normalization_closure_20261009'
original_hashes = json.loads((bundle / 'SHA256.json').read_text())
for name, digest in original_hashes.items():
    if sha(bundle / name) != digest:
        raise RuntimeError('Changed bundle source: ' + name)
config += sorted(path for path in bundle.glob('*') if path.is_file())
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
log = ROOT / 'docs/Parshin/PICARD_INVARIANT_NORMALIZATION2_2026-10-10.focused-check.txt'
log.write_bytes(result.stdout)
after = {str(path): sha(path) for path in files}
stable = before == after
passed = result.returncode == 0 and stable and all(
    marker.encode() in result.stdout for marker in ['PICARD_INVARIANT_NORMALIZATION2_KERNEL_PASSED'])
receipt = {
    'passed': passed, 'command': command, 'returncode': result.returncode,
    'source_closure_count': len(seen), 'source_scan_findings': findings,
    'inputs_unchanged': stable, 'input_sha256': before, 'log_sha256': sha(log),
    'git_head': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
    'scope': 'Actual completedBaseMap injection over arbitrary commutative coefficient rings, via explicit diagonal-slice raw retraction and proof it annihilates defining-ideal multiples. No domain/normality/grading premise for base injection. Actual coordinate regularity from coefficient-parameter regularity and actual ambient hypersurface nonzerodivisor over domains with nonzero parameter. Actual formal discriminant T^2-4s and its fraction-field image are nonsquare for a local PID domain, nonzero maximal-ideal parameter and 2 nonzero; actual generic quadratic root algebra is a domain. Actual iterated-series ring equivalence is proved by a coefficient antidiagonal bijection. Connecting the formal quadratic quotient to its finite polynomial model requires actual adic completeness and Weierstrass instantiation. Actual node normality and global stable geometry remain unproduced here. Peer packages separately supply actual signed grading, base-range equivalence and cover injection.'
}
(ROOT / 'docs/Parshin/PICARD_INVARIANT_NORMALIZATION2_2026-10-10.verification.json').write_text(
    json.dumps(receipt, indent=2) + '\n')
for line in result.stdout.decode().splitlines():
    if 'PICARD_INVARIANT_NORMALIZATION2' in line or line.startswith('error:') or 'Build completed' in line:
        print(line)
print(json.dumps({key: value for key, value in receipt.items() if key != 'input_sha256'}, indent=2))
sys.exit(0 if passed else 1)
