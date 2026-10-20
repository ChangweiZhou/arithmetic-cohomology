from pathlib import Path
import subprocess, os, json, hashlib, re
from datetime import datetime, timezone
root=Path.cwd(); own=root/'verification/source-faithful-restart/workers/shifts-she'
dirs=[own,own.parent/'descent-ipl',own.parent/'hull-quotient',own.parent/'volume-comparison',own.parents[1]]
env=dict(os.environ,LEAN_NUM_THREADS='2',XDG_CACHE_HOME=str(root/'.cache-home'),LEAN_PATH=':'.join(map(str,dirs)))
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
local=own/'ActualOriginalThetaResidueLocal.lean'
prior=json.loads((own/'ActualOriginalThetaResidueLocalVerification.json').read_text())
assert prior['source_sha256']==digest(local)
assert prior['olean_sha256']==digest(local.with_suffix('.olean'))
assert prior['audit_passed'] and prior['named_declarations']==25
modules=['ActualOriginalThetaResidueFibres','ActualOriginalThetaResiduePaths']
named={}
for m in modules:
    s=(own/(m+'.lean')).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|sorry|admit)\b',s,re.M)
    named[m]=re.findall(r'^(?:@\[[^\n]+\]\s*)?(?:(?:local|noncomputable)\s+)?(?:abbrev|def|theorem|lemma|instance|structure)\s+(\w+)',s,re.M)
audit=own/'ActualOriginalThetaResidueAudit.lean'
audit.write_text('import ActualOriginalThetaResiduePaths\n'+''.join('#print axioms Iut.SourceFaithful.'+m+'.'+n+'\n' for m,ns in named.items() for n in ns))
log=audit.with_suffix('.log')
with log.open('w') as out:
    result=subprocess.run(['lake','env','lean','--root='+str(own),'-DrelaxedAutoImplicit=false','-Dwarn.sorry=true',str(audit)],env=env,stdout=out,stderr=subprocess.STDOUT)
assert result.returncode==0,log.read_text()
s=log.read_text()
matched=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
matched +=[(n,'') for n in re.findall(r"'([^']+)' does not depend on any axioms",s)]
assert len(matched)==sum(map(len,named.values()))
used={n:sorted(x.strip() for x in a.split(',') if x.strip()) for n,a in matched}
expected={'Iut.SourceFaithful.'+m+'.'+n for m,ns in named.items() for n in ns}
assert set(used)==expected
allowed={'propext','Classical.choice','Quot.sound'}
assert all(set(v)<=allowed for v in used.values())
closure={}
def walk(f):
    k=str(f.relative_to(root))
    if k in closure:return
    closure[k]=digest(f)
    for imp in re.findall(r'^import ([A-Za-z0-9_.]+)',f.read_text(),re.M):
        paths=[d/Path(imp.replace('.','/')).with_suffix('.lean') for d in dirs]+[root/Path(imp.replace('.','/')).with_suffix('.lean')]
        g=next((p for p in paths if p.exists()),None)
        if g:walk(g)
walk(own/'ActualOriginalThetaResiduePaths.lean')
allmods=['ActualOriginalThetaResidueLocal']+modules
record={'verified_at':datetime.now(timezone.utc).isoformat(),'compile_passed':True,'audit_passed':True,'named_declarations':25+len(matched),'new_pending_audit_declarations':len(matched),'previous_fresh_local_audit_reused_without_rerun':'ActualOriginalThetaResidueLocalVerification.json','previous_local_verification_sha256':digest(own/'ActualOriginalThetaResidueLocalVerification.json'),'modules':{m:{'source_sha256':digest(own/(m+'.lean')),'olean_sha256':digest(own/(m+'.olean')),'export_log_sha256':digest(own/(m+'.log')),'named_declarations':25 if m==allmods[0] else len(named[m])} for m in allmods},'axioms':{**prior['axioms'],**used},'new_audit_sha256':digest(audit),'new_audit_log_sha256':digest(log),'source_closure':closure,'scope':'Actual original marked division-normalization residue restriction, continuous GK action on ALL genuine finite-etale fibers, and genuine-path transport through the existing native comparison. Marked residue/path existence and constant-compatible arithmetic/source-H/eta identification are explicit earlier obligations, not asserted; no log-domain membership, full theta-family membership or fixed-q comparison is assumed.'}
(own/'ActualOriginalThetaResidueVerification.json').write_text(json.dumps(record,indent=2)+'\n')
print(str(record['named_declarations'])+' fresh unique declarations verified; standard axioms only; prior Local25 audit reused without rerun',flush=True)
