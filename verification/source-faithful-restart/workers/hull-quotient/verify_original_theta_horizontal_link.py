#!/usr/bin/env python3
"""Scoped actual arch finite-N fields required for the full horizontal strip.
Existing passing exports/audits are reused only with exact source+olean hashes.
This does not certify a complete source F-prime-strip/Lambda/Ind3/E1/E2.
"""
from pathlib import Path
from datetime import datetime,timezone
import os,json,re
import verify_arithmetic as v
modules=['ActualOriginalThetaHorizontalLinkArch','ActualOriginalThetaHorizontalLinkArchPoly']
env=os.environ.copy();env['LEAN_NUM_THREADS']='1'
paths=(v.HERE,v.HERE.parent/'descent-ipl',v.HERE.parent/'shifts-she',v.HERE.parent/'volume-comparison',v.SCOPED)
env['LEAN_PATH']=':'.join(map(str,paths));env['XDG_CACHE_HOME']=str(v.PROJECT/'.cache-home')
records=[]
for module in modules:
    source=v.HERE/(module+'.lean');clean=v.uncomment(source.read_text())
    if re.search(r'^\s*(?:axiom|opaque)\s|\b(?:sorry|admit)\b',clean,re.M):
        raise RuntimeError('Unproved declaration/placeholder in '+module)
    names=v.declarations(source.read_text())
    previous=v.HERE/'tmp/horizontal-arch-export.json'
    r=json.loads(previous.read_text()) if module==modules[0] and previous.exists() else None
    if not (r and r['source_sha256']==v.sha(source) and
            r['olean_sha256']==v.sha(v.HERE/(module+'.olean'))):
        r=v.run(module,env)
    output=(v.HERE/(module+'.log')).read_text()
    found=re.findall(r'depends on axioms:\s*\[([^]]*)\]',output,re.S)
    bad=[a.strip() for ax in found for a in ax.split(',') if a.strip() not in v.ALLOWED]
    count=len(re.findall(r'depends on axioms:|does not depend on any axioms',output))
    if bad or count!=len(names):raise RuntimeError(f'Audit failed: {bad}, {count}!={len(names)}')
    r.update(declarations=names,audited_declarations=count,
             olean_sha256=v.sha(v.HERE/(module+'.olean')))
    records.append(r);print(f'PASS {module} {count}',flush=True)

# Pin every available non-Mathlib transitive source on this local native chain.
seen={};queue=list(modules)
while queue:
    module=queue.pop()
    if module.startswith('Mathlib.') or module in seen:continue
    candidates=[root/(module.replace('.','/')+'.lean') for root in (*paths,v.PROJECT)]
    source=next((p for p in candidates if p.exists()),None)
    if source is None:continue
    seen[module]=source
    queue.extend(re.findall(r'^import\s+(\S+)',source.read_text(),re.M))
bindings=[*seen.values(),v.PROJECT/'references/iut1.txt',v.PROJECT/'references/iut2.txt',
          v.PROJECT/'references/iut3.txt',v.PROJECT/'lean-toolchain',v.PROJECT/'lake-manifest.json']
result={
 'scope':'Required ARCH component of IUTII4.9(v) enhanced F-prime-strip: actual finite-N complex function/Frobenioid quotients and all transitions; same radial divisor/realification; continuous same-Circle Kummer surjections with exact N-torsion kernel; actual quotient-circle identification and simultaneous full native compact-unit automorphism transport. NOT an entire enhanced F-prime-strip/Lambda, source Env-Gau-LGP identification, whole all-log/Ind3 or E1/E2.',
 'verified_at':datetime.now(timezone.utc).isoformat(),'records':records,
 'audited_declarations':sum(r['audited_declarations'] for r in records),
 'allowed_axioms':sorted(v.ALLOWED),
 'source_bindings':[{'path':str(p.relative_to(v.PROJECT)),'sha256':v.sha(p)} for p in sorted(set(bindings))],
 'horizontal_application':'OPEN: actual successor whole-field image in SAME predecessor logarithmic packet and its III3.7 global/local-rho transport not yet supplied; Worker4 owns that vertical-source ABI.',
 'source_statement':'Earlier joint I/II/III3.3/3.4/3.7/3.8 source construction may be a scoped input after faithful same-object typing. No comparison statement is an input.'}
f=v.HERE/'original-theta-horizontal-link-verification-result.json';t=f.with_suffix('.json.tmp');t.write_text(json.dumps(result,indent=2)+'\n');t.replace(f)
print(f'PASS required arch component {result["audited_declarations"]}; whole horizontal application OPEN',flush=True)
