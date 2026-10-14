#!/usr/bin/env python3
"""Build and audit the concrete cycle-geometry prerequisite package only."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
PREFIX = 'RequestProject/Parshin/CycleGeometry'
DOC = ROOT/'docs/Parshin'
NAMES = ['ActualSourceField', 'QuadraticPointDescent', 'ActualSections',
         'InfinityQuotient', 'AffineQuotient', 'FrobeniusFixedIdeal',
         'ActualFrobeniusScheme', 'ActualSourceDivisor', 'DyadicClass',
         'ConcreteFrobeniusClass', 'ActualPointBridge']
runs, logs = [], []
generated = ROOT/PREFIX/'ActualSourceDivisor.lean'
before = generated.read_bytes()
subprocess.run([sys.executable, 'scripts/generate_actual_source_divisor.py'], cwd=ROOT, check=True)
assert generated.read_bytes() == before, 'generated source mismatch'
paths = [ROOT/PREFIX/(n+'.lean') for n in NAMES]
paths += [ROOT/(PREFIX+'.lean'), ROOT/PREFIX/'KernelAudit.lean']
for path in paths:
    relative = path.relative_to(ROOT).as_posix()
    cmd = ['lake', 'env', 'lean', '-j1']
    if path.name != 'KernelAudit.lean':
        artifact = Path('.lake/build/lib/lean')/Path(relative).with_suffix('.olean')
        (ROOT/artifact).parent.mkdir(parents=True, exist_ok=True)
        cmd += ['-o', str(artifact)]
    cmd += [relative]
    start = time.monotonic()
    result = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    runs.append({'source': relative, 'command': cmd, 'exit_code': result.returncode,
                 'seconds': round(time.monotonic()-start, 3),
                 'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest()})
    logs.append(relative+'\n'+result.stdout)
    print(relative, result.returncode, flush=True)
    if result.returncode:
        print(result.stdout, flush=True)
        raise SystemExit(result.returncode)
audit = logs[-1]
assert 'CYCLE_GEOMETRY_KERNEL_PASSED' in audit
exact = subprocess.run([sys.executable, 'scripts/check_cycle_geometry.py'], cwd=ROOT,
                       text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
if exact.returncode:
    raise RuntimeError(exact.stdout)
checks = json.loads(exact.stdout)
logs.append('scripts/check_cycle_geometry.py\n'+exact.stdout)
named = sum(len(re.findall(r'^theorem ', (ROOT/PREFIX/(n+'.lean')).read_text(), re.M)) for n in NAMES)
receipt = {'scope': 'eleven implementation modules, umbrella and kernel audit; no full repository build',
           'verified_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
           'previous_head': '54290713d482172f6f2a7462b24f7433ad0e0611',
           'runs': runs, 'named_theorems': named, 'kernel_audit': audit,
           'exact_geometry_checks': checks, 'generator_byte_identical': True,
           'lean_toolchain': (ROOT/'lean-toolchain').read_text().strip(),
           'remaining_geometric_obligations': [
               'Glue quotient charts and extend to a proper global morphism; prove source smoothness and canonical divisor push identity.',
               'Construct actual Jacobian/Prym/Poincare/Ceresa extraction and prove specialization equals the displayed divisor in integral or dyadic coefficients.',
               'Prove torsion sections constant, source section span and actual cycle covariance; then compute c.',
               'Complete proper stable models/Petri lattices and archimedean terms before asserting the genus-three BMY target.']}
(DOC/'CYCLE_GEOMETRY_20261014.verification.json').write_text(json.dumps(receipt, indent=2)+'\n')
(DOC/'CYCLE_GEOMETRY_20261014.focused-check.txt').write_text('\n'.join(logs))
print(json.dumps({'named_theorems': named, 'compile_audit_steps': len(runs),
                  'exact_geometry_checks': checks['checks'], 'kernel': 'PASS'}), flush=True)
