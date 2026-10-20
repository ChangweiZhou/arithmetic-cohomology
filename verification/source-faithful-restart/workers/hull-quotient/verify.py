#!/usr/bin/env python3
"""Check the exact general Frobenioid constructions used by III cQ3.

This is a bounded source-construction audit, not an arithmetic Corollary 3.12
verification or full lake build. No quotient universal property is claimed.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
SCOPED = HERE.parent.parent
PROJECT = SCOPED.parent.parent
MODULES = ('SourceFrobenioidBasic', 'SourceFrobenioidDefs',
           'SourceFrobenioidStructurePoly', 'SourceFrobenioidPullbackActions',
           'SourceFrobenioidFormalQuotient')
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def uncomment(source):
    return re.sub(r'/\*.*?\*/|/-.*?-/', '', source, flags=re.S)

def names(source):
    stack = []
    result = []
    for line in uncomment(source).splitlines():
        if line.startswith('namespace '):
            stack.append(line.split()[1])
        elif line.startswith('end '):
            if not stack or line.split()[1] != stack[-1]:
                raise RuntimeError(f'Unexpected namespace end: {line}')
            stack.pop()
        else:
            m = re.match(r'^(?:@\[[^]]*\]\s*)?(?:noncomputable\s+)?'
                         r'(?:def|abbrev|theorem|lemma|structure|class)\s+([A-Za-z_][\w\'.]*)', line)
            if m:
                result.append('.'.join(stack+[m[1]]))
    return result


def run(module, env, audit=False):
    source = HERE / f'{module}.lean'
    log = HERE / f'{module}.log'
    command = ['lake', 'env', 'lean', f'--root={HERE}', '-DrelaxedAutoImplicit=false',
               '-Dwarn.sorry=true', str(source)]
    if not audit:
        command += ['-o', str(HERE/f'{module}.olean')]
    with log.open('w') as f:
        r = subprocess.run(command, cwd=PROJECT, env=env, stdout=f, stderr=subprocess.STDOUT)
    output = log.read_text()
    if r.returncode or 'declaration uses' in output or 'error:' in output:
        raise RuntimeError(f'{module}: Lean failure; read {log}\n{output}')
    return {'module':module,'source_sha256':sha(source),'returncode':r.returncode,
            'log':str(log.relative_to(PROJECT))}


def main():
    env = os.environ.copy()
    env['LEAN_NUM_THREADS'] = '2'
    env['LEAN_PATH'] = str(HERE)+':'+str(SCOPED)
    env['XDG_CACHE_HOME'] = str(PROJECT/'.cache-home')
    bindings = json.loads((HERE/'ported-source-bindings.json').read_text())
    for binding in bindings:
        if sha(Path(binding['source'])) != binding['source_sha256']:
            raise RuntimeError('Upstream port source changed')
        if sha(HERE/binding['copy']) != binding['copy_sha256']:
            raise RuntimeError('Port copy changed')
    records = []
    for module in MODULES:
        source = uncomment((HERE/f'{module}.lean').read_text())
        if re.search(r'^\s*(?:axiom|opaque)\s|\b(?:sorry|admit)\b', source, re.M):
            raise RuntimeError(f'{module}: placeholder or unproved declaration')
        for dep in re.findall(r'^import\s+(\S+)', source, re.M):
            if not (dep.startswith('Mathlib.') or dep in MODULES or dep=='SourceLocalGlobalCollections'):
                raise RuntimeError(f'{module}: undeclared import {dep}')
        records.append(run(module, env))
        print(f'PASS {module}', flush=True)
    audited = []
    for module in MODULES[2:]:
        audited += names((HERE/f'{module}.lean').read_text())
    audit = '\n'.join('import '+m for m in MODULES[2:])+'\n\n'
    audit += '\n'.join('#print axioms '+name for name in audited)+'\n'
    (HERE/'CombinedAudit.lean').write_text(audit)
    audit_record = run('CombinedAudit', env, audit=True)
    output = (HERE/'CombinedAudit.log').read_text()
    bad = []
    for axlist in re.findall(r'depends on axioms:\s*\[([^]]*)\]', output, re.S):
        bad += [x.strip() for x in axlist.split(',') if x.strip() not in ALLOWED_AXIOMS]
    if bad:
        raise RuntimeError('Unexpected axioms: '+str(bad))
    lines = len(re.findall(r"depends on axioms:|does not depend on any axioms", output))
    if lines != len(audited):
        raise RuntimeError(f'Audit declaration count mismatch: {lines} != {len(audited)}')
    result = {'scope':'Exact general cQ3 source constructions; arithmetic determinant/localization and IUT action identifications remain open',
              'verified_at':datetime.now(timezone.utc).isoformat(),
              'modules':records,'audit':audit_record,'audited_declarations':len(audited),
              'declarations':audited,'allowed_axioms':sorted(ALLOWED_AXIOMS),
              'ported_source_bindings':bindings,
              'local_global_source_sha256':sha(SCOPED/'SourceLocalGlobalCollections.lean'),
              'lean_toolchain':(PROJECT/'lean-toolchain').read_text().strip()}
    (HERE/'verification-result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(f'PASS {len(audited)} new source-construction declarations; standard axioms only', flush=True)

if __name__=='__main__':
    main()
