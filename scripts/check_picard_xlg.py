#!/usr/bin/env python3
"""Frozen-source focused Lean/kernel gate for Picard XLG."""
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

modules = ['RequestProject.Parshin.PicardXLG.Audit']
for module in modules:
    visit(module)
config = [ROOT / name for name in ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain',
                                        'scripts/check_picard_xlg.py', 'scripts/check_source.py']]
bundle = ROOT / 'docs/Parshin/sources/picard_xlg_20261009'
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
log = ROOT / 'docs/Parshin/PICARD_XLG_2026-10-09.focused-check.txt'
log.write_bytes(result.stdout)
after = {str(path): sha(path) for path in files}
stable = before == after
passed = result.returncode == 0 and stable and all(
    marker.encode() in result.stdout for marker in ['PICARD_XLG_KERNEL_PASSED'])
receipt = {
    'passed': passed, 'command': command, 'returncode': result.returncode,
    'source_closure_count': len(seen), 'source_scan_findings': findings,
    'inputs_unchanged': stable, 'input_sha256': before, 'log_sha256': sha(log),
    'git_head': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
    'scope': 'XLG: actual homogeneous coordinate matrix determinant; primitive residue scalar and existing wild frame determinant cancellation, including squared coefficient; explicit positive scalar section norm and exact log/Noether identities; positive compact minimum produced from continuity and positivity; uniform normalized defect upper bound from that minimum and a delta lower wall. No geometric ternary discriminant, global primitive chi18 section/descent, integral Hodge lattice, actual attachment differential orders/non-Weierstrass assertion, stable models, analytic delta lower wall, or unconditional arithmetic result is claimed.'
}
(ROOT / 'docs/Parshin/PICARD_XLG_2026-10-09.verification.json').write_text(
    json.dumps(receipt, indent=2) + '\n')
for line in result.stdout.decode().splitlines():
    if 'PICARD_XLG' in line or line.startswith('error:') or 'Build completed' in line:
        print(line)
print(json.dumps({key: value for key, value in receipt.items() if key != 'input_sha256'}, indent=2))
sys.exit(0 if passed else 1)
