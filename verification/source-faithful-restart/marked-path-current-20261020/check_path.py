"""Check only the missing pinned Pi1 closure and the existing affine path bridge."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import os
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HULL = HERE.parent / 'workers/hull-quotient'
PLAN = json.loads((HERE / 'point-dependency-plan.json').read_text())

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def now():
    return datetime.now(timezone.utc).isoformat()

def save():
    temp = HERE / 'result.json.tmp'
    temp.write_text(json.dumps(state, indent=2) + '\n')
    temp.replace(HERE / 'result.json')

if (HERE / 'result.json').exists():
    prior = json.loads((HERE / 'result.json').read_text())
    if (prior.get('state') == 'passed'
        and prior.get('manifest_sha256') == sha(ROOT / 'lake-manifest.json')
        and prior.get('toolchain') == (ROOT / 'lean-toolchain').read_text().strip()
        and all((ROOT / item['source']).exists()
                and sha(ROOT / item['source']) == item['source_sha256']
                and Path(item['command'][-1]).exists()
                and sha(item['command'][-1]) == item['olean_sha256']
                and sha(HERE / (item['module'] + '.log')) == item['log_sha256']
                for item in prior['checks'] if 'command' in item)):
        print('Existing successful check records match; no passing build rerun.')
        raise SystemExit(0)

state = {'started_at': now(), 'state': 'running', 'scope':
    'Missing pinned Pi1 artifacts and existing generic/affine path only. '
    'No full build, actual residue, geometric connectedness or tempered comparison claimed.',
    'toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
    'manifest_sha256': sha(ROOT / 'lake-manifest.json'), 'checks': []}
save()
lean = subprocess.check_output(['lake', 'env', 'which', 'lean'], cwd=ROOT, text=True).strip()
paths = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT,
                                text=True).strip()
env = os.environ.copy()
env.update(LEAN_PATH=str(HERE) + ':' + paths, LEAN_NUM_THREADS='1')
options = ['-DElab.async=false', '-DautoImplicit=false',
           '-Dbackward.isDefEq.respectTransparency=false',
           '-DmaxSynthPendingDepth=3', '-Dbackward.defeqAttrib.useBackward=true',
           '-Dwarn.sorry=true']
jobs = []
for item in PLAN['missing_in_dependency_order']:
    package_root = ROOT / '.lake/packages' / item['package']
    relative_module = Path(item['module'].replace('.', '/'))
    source = package_root / relative_module.with_suffix('.lean')
    output = package_root / '.lake/build/lib/lean' / relative_module.with_suffix('.olean')
    if output.exists():
        state['checks'].append({'module': item['module'], 'state': 'existing_not_rerun',
                                'source_sha256': sha(source), 'olean_sha256': sha(output)})
        continue
    jobs.append((item['module'], source, output, package_root))
for module in ['ActualOriginalThetaFiberFunctorPath', 'ActualOriginalThetaAffineSchemePath']:
    jobs.append((module, HULL / (module + '.lean'), HERE / (module + '.olean'), HULL))

for module, source, output, root in jobs:
    print('Checking ' + module, flush=True)
    output.parent.mkdir(parents=True, exist_ok=True)
    log = HERE / (module + '.log')
    command = [lean, '--root=' + str(root), *options, str(source), '-o', str(output)]
    record = {'module': module, 'source': str(source.relative_to(ROOT)),
              'source_sha256': sha(source), 'command': command, 'started_at': now()}
    start = time.monotonic()
    with log.open('w') as stream:
        completed = subprocess.run(command, cwd=ROOT, env=env, stdout=stream,
                                   stderr=subprocess.STDOUT)
    record.update(exit_code=completed.returncode, seconds=round(time.monotonic()-start, 2),
                  log_sha256=sha(log))
    if completed.returncode:
        output.unlink(missing_ok=True)
        record['state'] = 'failed'
        state['checks'].append(record)
        state.update(state='failed', finished_at=now(), failed_module=module)
        save()
        print(log.read_text()[-6000:], flush=True)
        raise SystemExit(completed.returncode)
    audit = re.findall(r'depends on axioms:\s*\[([^]]*)\]', log.read_text(), re.S)
    unexpected = sorted({axiom.strip() for group in audit for axiom in group.split(',')
                         if axiom.strip() not in {'propext', 'Classical.choice', 'Quot.sound'}})
    record.update(state='passed', olean_sha256=sha(output),
                  printed_axiom_audits=len(audit), unexpected_axioms=unexpected)
    expected = {'ActualOriginalThetaFiberFunctorPath': 3,
                'ActualOriginalThetaAffineSchemePath': 10}.get(module)
    state['checks'].append(record)
    save()
    print('Passed ' + module + ' (' + str(record['seconds']) + 's)', flush=True)
    if unexpected or (expected is not None and len(audit) != expected):
        state.update(state='axiom_audit_failed', finished_at=now())
        save()
        raise SystemExit(1)
state.update(state='passed', finished_at=now())
save()
print('Scoped path checks passed; source application remains open.', flush=True)
