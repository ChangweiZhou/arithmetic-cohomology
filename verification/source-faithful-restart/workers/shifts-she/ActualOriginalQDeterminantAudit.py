from pathlib import Path
import subprocess, os, json, hashlib, re
from datetime import datetime, timezone
root=Path.cwd(); own=root/'verification/source-faithful-restart/workers/shifts-she'
dirs=[own,own.parent/'descent-ipl',own.parent/'hull-quotient',own.parent/'volume-comparison',own.parents[1]]
modules=['ActualOriginalQDeterminantStructure','ActualOriginalQDeterminantTensorTwist',
         'ActualOriginalQDeterminantNative','ActualOriginalQDeterminantRoots',
         'ActualOriginalQDeterminantLocalization']
names=[]; sources={}
for module in modules:
    file=own/(module+'.lean');s=file.read_text(); cache=file.with_suffix('.olean')
    assert cache.exists() and cache.stat().st_mtime>=file.stat().st_mtime,(module,'cache stale')
    assert not re.search(r'^\s*(?:axiom|opaque|sorry|admit)\b',s,re.M)
    ns=re.findall(r'^(?:@\[[^\n]+\]\s*)?(?:(?:local|noncomputable)\s+)?(?:abbrev|def|theorem|lemma|instance|structure)\s+(\w+)',s,re.M)
    names +=['Iut.SourceFaithful.'+module+'.'+n for n in ns]
    sources[module]={'named_declarations':len(ns),'source':str(file.relative_to(root)),
                     'source_sha256':hashlib.sha256(file.read_bytes()).hexdigest(),
                     'olean_sha256':hashlib.sha256(cache.read_bytes()).hexdigest()}
audit=own/'ActualOriginalQDeterminantAudit.lean'
audit.write_text('import ActualOriginalQDeterminantLocalization\n\n'+
                 '\n'.join('#print axioms '+n for n in names)+'\n')
env=dict(os.environ,LEAN_NUM_THREADS='2',XDG_CACHE_HOME=str(root/'.cache-home'),LEAN_PATH=':'.join(map(str,dirs)))
with audit.with_suffix('.log').open('w') as out:
    c=subprocess.run(['lake','env','lean','--root='+str(own),'-DrelaxedAutoImplicit=false',str(audit)],env=env,stdout=out,stderr=subprocess.STDOUT)
log=audit.with_suffix('.log').read_text()
assert c.returncode==0,log
matches=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)
matches +=[(n,'') for n in re.findall(r"'([^']+)' does not depend on any axioms",log)]
assert len(matches)==len(names),(len(matches),len(names),log)
used={n:sorted(x.strip() for x in a.split(',') if x.strip()) for n,a in matches}
assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in used.values()),used
closure={}
def walk(file):
    key=str(file.relative_to(root))
    if key in closure:return
    closure[key]=hashlib.sha256(file.read_bytes()).hexdigest()
    for imp in re.findall(r'^import ([A-Za-z0-9_.]+)',file.read_text(),re.M):
        stem=Path(imp.replace('.','/')).with_suffix('.lean')
        dep=next((p/stem for p in dirs+[root] if (p/stem).exists()),None)
        if dep:walk(dep)
for module in modules:walk(own/(module+'.lean'))
result={'compile_passed':True,'axiom_audit_passed':True,'named_declarations':len(names),
        'verified_at':datetime.now(timezone.utc).isoformat(),'modules':sources,'axioms':used,
        'audit_sha256':hashlib.sha256(audit.read_bytes()).hexdigest(),'source_closure':closure,
        'unconditional':'Original rootFiber q ideals, literal actual tensor twist, normalized exterior determinant ideals, source weights/commonM d*k=M, native fixed-prequotient q generator/own-mu mark, actual finite-stage M-roots and unchangedrho coordinate/sign.',
        'conditional':'Source r_v arithmetic-degree rewrite uses displayed exact ordinary FiniteCompletionDegreeFormula, not an axiom or a q-comparison assumption.',
        'not_proved':'Canonical normalized EtTh/mu-minus/theta evaluation binding to this native marked q diagram; original global q-pilot realization under source all-log/Kummer functors; Theta prescribed-family membership and Cor3.12 comparison.'}
(own/'ActualOriginalQDeterminantVerification.json').write_text(json.dumps(result,indent=2)+'\n')
print(str(len(names))+' new declarations audited; standard axioms only',flush=True)
