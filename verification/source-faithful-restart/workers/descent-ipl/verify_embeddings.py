#!/usr/bin/env python3
"""Reproduce the bounded IPL and actual finite-field embedding audit."""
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
env = dict(os.environ, LEAN_NUM_THREADS='2', LEAN_PATH=f'{HERE}:{BASE}',
           XDG_CACHE_HOME=str(ROOT / '.cache-home'))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def without_comments(text):
    output, depth, i = [], 0, 0
    while i < len(text):
        if text[i:i+2] == '/-':
            depth += 1
            i += 2
        elif depth and text[i:i+2] == '-/':
            depth -= 1
            i += 2
        elif not depth and text[i:i+2] == '--':
            end = text.find('\n', i)
            i = len(text) if end == -1 else end
        else:
            if not depth or text[i] == '\n':
                output.append(text[i] if not depth else '\n')
            i += 1
    return ''.join(output)

modules = ('KummerDefinedIPL', 'ActualLocalEmbeddingSystem', 'LocalEmbeddingCombinedAudit')
records = []
for module in modules:
    path = HERE / (module + '.lean')
    if re.search(r'\b(?:sorry|admit)\b|^\s*(?:axiom|opaque)\b',
                 without_comments(path.read_text()), re.M):
        raise SystemExit(f'Unproved declaration in {path}')
    command = ['lake', 'env', 'lean', f'--root={HERE}', '-DrelaxedAutoImplicit=false',
               '-Dwarn.sorry=true', str(path)]
    if not module.endswith('Audit'):
        command += ['-o', str(HERE / (module + '.olean'))]
    with (HERE / (module + '.log')).open('w') as log:
        process = subprocess.run(command, cwd=ROOT, env=env, stdout=log,
                                 stderr=subprocess.STDOUT)
    records.append(dict(module=module, exit_code=process.returncode,
                        source_sha256=digest(path), command=command))
    if process.returncode:
        raise SystemExit(f'Failed {module}; see its log')

audit_path = HERE / 'LocalEmbeddingCombinedAudit.lean'
audit_log = (HERE / 'LocalEmbeddingCombinedAudit.log').read_text()
expected = len(re.findall(r'^#print axioms ', audit_path.read_text(), re.M))
rows = re.findall(r'depends on axioms:\s*\[([^]]*)\]', audit_log, re.S)
axioms = {name.strip() for row in rows for name in row.split(',') if name.strip()}
# Lean reports some computable definitions with no axioms in this form instead.
without_axioms = len(re.findall(r'does not depend on any axioms', audit_log))
if len(rows) + without_axioms != expected:
    raise SystemExit(f'Incomplete audit: {len(rows) + without_axioms}/{expected}')
if not axioms <= {'propext', 'Classical.choice', 'Quot.sound'}:
    raise SystemExit(f'Unexpected axioms: {axioms}')

bindings = [BASE / name for name in ('ActualGaloisUnits.lean', 'ActualLocalUnitSystem.lean',
                                    'SourceIPLPath.lean', 'SourceFunctorialDescent.lean')]
bindings += [ROOT / 'references' / name for name in ('iut2.pdf', 'iut3.pdf', 'FrdI.pdf')]
result = dict(
    status='pass', completed_at=datetime.now(timezone.utc).isoformat(),
    scope='11 prescribed IPL calculations plus actual finite-local-field embedding, unit/rational-function and root-marking transport. No global marked cQ3 realization or Corollary3.12 proof.',
    named_declarations_audited=expected, records=records, axioms=sorted(axioms),
    source_bindings={str(p.relative_to(ROOT)): digest(p) for p in bindings},
    lean_toolchain=(ROOT / 'lean-toolchain').read_text().strip(),
    mathlib_commit=subprocess.check_output(['git', 'rev-parse', 'HEAD'],
                        cwd=ROOT / '.lake/packages/mathlib', text=True).strip(),
    full_lake_build=False)
(HERE / 'embedding-verification-result.json').write_text(json.dumps(result, indent=2)+'\n')
print(json.dumps(dict(status='pass', named_declarations_audited=expected, axioms=sorted(axioms))))
