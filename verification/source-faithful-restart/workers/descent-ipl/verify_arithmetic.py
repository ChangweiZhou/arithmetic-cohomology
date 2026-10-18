#!/usr/bin/env python3
"""Scoped construction audit. Pass --reuse-compiled after individual CLI checks."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BASE = ROOT / 'verification/source-faithful-restart'
MODULES = ['KummerDefinedIPL', 'ActualLocalEmbeddingSystem', 'SourceFrobenioidModel',
           'SourceFrobenioidModelFrobenioid', 'ActualArithmeticLineBundle',
           'ActualArithmeticFractionalIdeal', 'ActualGlobalRealified',
           'SourceFrobenioidOrbitBase', 'ActualGaloisFrobenioidModel',
           'ActualPAdicGaloisFrobenioid', 'ActualNativeGlobalPilot',
           'ActualLocalFieldRealization', 'ActualCompletionTower']
parser = argparse.ArgumentParser()
parser.add_argument('--reuse-compiled', action='store_true')
parser.add_argument('--reuse-audit', action='store_true',
                    help='Reuse a completed audit log newer than all audited sources and objects')
args = parser.parse_args()
env = dict(os.environ, LEAN_NUM_THREADS='2', LEAN_PATH=':'.join(map(str,
           [HERE, BASE, HERE.parent/'hull-quotient'])),
           XDG_CACHE_HOME=str(ROOT/'.cache-home'))

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def clean(text):
    out, depth, index = [], 0, 0
    while index < len(text):
        if text[index:index+2] == '/-':
            depth += 1
            index += 2
        elif depth and text[index:index+2] == '-/':
            depth -= 1
            index += 2
        elif not depth and text[index:index+2] == '--':
            end = text.find('\n', index)
            index = len(text) if end == -1 else end
        else:
            if not depth:
                out.append(text[index])
            elif text[index] == '\n':
                out.append('\n')
            index += 1
    return ''.join(out)

records = []
for module in MODULES + ['ArithmeticRealizationAudit']:
    source = HERE/(module+'.lean')
    if re.search(r'\b(?:sorry|admit)\b|^\s*(?:axiom|opaque)\b', clean(source.read_text()), re.M):
        raise SystemExit(f'Unproved declaration: {source}')
    is_audit = module == 'ArithmeticRealizationAudit'
    cached = HERE/(module+'.olean')
    command = ['lake', 'env', 'lean', f'--root={HERE}', '-DrelaxedAutoImplicit=false',
               '-Dwarn.sorry=true', str(source)]
    if not is_audit:
        command += ['-o', str(cached)]
    reused = (args.reuse_compiled and not is_audit) or (args.reuse_audit and is_audit)
    if reused:
        if is_audit:
            audit_log = HERE/'ArithmeticRealizationAudit.log'
            inputs = [HERE/(n+ext) for n in MODULES for ext in ['.lean', '.olean']] + [source]
            if not audit_log.exists() or any(audit_log.stat().st_mtime_ns < p.stat().st_mtime_ns for p in inputs):
                raise SystemExit('Audit log is stale; rerun without --reuse-audit')
        elif not cached.exists() or cached.stat().st_mtime_ns < source.stat().st_mtime_ns:
            raise SystemExit(f'Compile changed source first: {module}')
        code = 0
    else:
        with (HERE/(module+'.log')).open('w') as log:
            code = subprocess.run(command, cwd=ROOT, env=env, stdout=log,
                                  stderr=subprocess.STDOUT).returncode
    records.append(dict(module=module, exit_code=code, source_sha256=sha(source),
                        compiled_olean_sha256=sha(cached) if not is_audit else None,
                        reused_compilation=reused, command=command))
    if code:
        raise SystemExit(f'Lean failed: {module}; see its log')

audit = (HERE/'ArithmeticRealizationAudit.log').read_text()
expected = len(re.findall(r'^#print axioms ', (HERE/'ArithmeticRealizationAudit.lean').read_text(), re.M))
rows = re.findall(r'depends on axioms:\s*\[([^]]*)\]', audit, re.S)
count = len(rows) + len(re.findall(r'does not depend on any axioms', audit))
axioms = sorted({x.strip() for row in rows for x in row.split(',') if x.strip()})
if count != expected or not set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}:
    raise SystemExit(f'Incomplete/unexpected audit: {count}/{expected}, {axioms}')

# Bind imported arithmetic and source-construction files recursively. This
# is source provenance, not a claim to recompile their entire dependency tree.
pending = []
for name in MODULES:
    pending += re.findall(r'^import ([A-Za-z0-9_.]+)$', clean((HERE/(name+'.lean')).read_text()), re.M)
bindings = {}
source_roots = [HERE, BASE, HERE.parent/'hull-quotient', ROOT] + sorted(
    p for p in (ROOT/'.lake/packages').iterdir() if p.is_dir())
while pending:
    name = pending.pop()
    if name == 'Mathlib' or name.startswith('Mathlib.') or name in bindings:
        continue
    path = next((folder/(name.replace('.', '/')+'.lean') for folder in
                source_roots
                if (folder/(name.replace('.', '/')+'.lean')).exists()), None)
    if path is None:
        raise SystemExit(f'Missing import source: {name}')
    bindings[name] = dict(path=str(path.relative_to(ROOT)), sha256=sha(path))
    pending += re.findall(r'^import ([A-Za-z0-9_.]+)$', clean(path.read_text()), re.M)

result = dict(status='pass', completed_at=datetime.now(timezone.utc).isoformat(),
    scope='Scoped actual global arithmetic/local Galois Frobenioid construction, native pilot divisor/root normalization, completion embedding/tower and unit/root transport. Includes upstream ports. No complete marked bounded IUT output or Corollary3.12.',
    named_declarations_audited=count, axioms=axioms, records=records,
    imported_source_bindings=bindings,
    mathlib_commit=subprocess.check_output(['git', 'rev-parse', 'HEAD'],
                   cwd=ROOT/'.lake/packages/mathlib', text=True).strip(),
    lean_toolchain=(ROOT/'lean-toolchain').read_text().strip(), full_lake_build=False)
(HERE/'arithmetic-verification-result.json').write_text(json.dumps(result, indent=2)+'\n')
print(json.dumps(dict(status='pass', named_declarations_audited=count, axioms=axioms)))
