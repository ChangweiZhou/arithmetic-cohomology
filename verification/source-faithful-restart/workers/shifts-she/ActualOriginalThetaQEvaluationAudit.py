from pathlib import Path
import subprocess,os,re,json,hashlib
from datetime import datetime,timezone
root=Path.cwd(); own=root/'verification/source-faithful-restart/workers/shifts-she'
modules=['ActualOriginalThetaQEvaluationPoints','ActualOriginalThetaQEvaluationAnalytic','ActualOriginalThetaQEvaluationIntegral','ActualOriginalThetaQEvaluationEndpoint']
dirs=[own,own.parent/'descent-ipl',own.parent/'hull-quotient',own.parent/'volume-comparison',own.parents[1]]
env=dict(os.environ,LEAN_NUM_THREADS='2',XDG_CACHE_HOME=str(root/'.cache-home'),LEAN_PATH=':'.join(map(str,dirs)))
names=[]
for mod in modules:
    source=(own/(mod+'.lean')).read_text()
    assert not re.search(r'\b(?:sorry|admit|axiom|opaque)\b',re.sub(r'/\*.*?\*/|--[^\n]*','',source,flags=re.S)),mod
    ds=re.findall(r'^(?:@\[[^\n]+\]\s*)?(?:(?:local|noncomputable)\s+)?(?:abbrev|def|theorem|lemma|instance|structure)\s+(\w+)',source,re.M)
    names += ['Iut.SourceFaithful.'+mod+'.'+n for n in ds]
assert len(names)==len(set(names))
audit=own/'ActualOriginalThetaQEvaluationAudit.lean'
audit.write_text('import ActualOriginalThetaQEvaluationEndpoint\nimport ActualOriginalThetaQEvaluationIntegral\n'+'\n'.join('#print axioms '+n for n in names)+'\n')
log=audit.with_suffix('.log')
with log.open('w') as out:
    c=subprocess.run(['lake','env','lean','--root='+str(own),'-DrelaxedAutoImplicit=false','-Dwarn.sorry=true',str(audit)],env=env,stdout=out,stderr=subprocess.STDOUT)
assert c.returncode==0,log.read_text()
s=log.read_text()
matches=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
matches += [(n,'') for n in re.findall(r"'([^']+)' does not depend on any axioms",s)]
assert set(n for n,_ in matches)==set(names),(len(names),len(matches))
axioms={n:sorted(a.strip() for a in ax.split(',') if a.strip()) for n,ax in matches}
allowed={'propext','Classical.choice','Quot.sound'}
assert all(set(ax)<=allowed for ax in axioms.values()),axioms
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
closure={}
def walk(p):
    key=str(p.relative_to(root))
    if key in closure:return
    closure[key]=digest(p)
    for imp in re.findall(r'^import ([A-Za-z0-9_.]+)',p.read_text(),re.M):
        path=Path(imp.replace('.','/')).with_suffix('.lean')
        f=next((d/path for d in dirs+[root] if (d/path).exists()),None)
        if f:walk(f)
for mod in modules:walk(own/(mod+'.lean'))
record={'verified_at':datetime.now(timezone.utc).isoformat(),'compile_passed':True,'audit_passed':True,'named_declarations':len(names),'axioms':axioms,'modules':{m:{'source_sha256':digest(own/(m+'.lean')),'olean_sha256':digest(own/(m+'.olean')),'export_log_empty':not (own/(m+'.log')).read_text()} for m in modules},'source_closure':closure,'audit_sha256':digest(audit),'scope':'Actual original Tate covering points, signed-series integral-unit standard inverse-ell normalization/full mu2ell value fiber, derived first value original q mark applied to q96. Canonical EtTh eta/doubled-cover residue/source all-log comparison not proved or assumed.'}
(own/'ActualOriginalThetaQEvaluationVerification.json').write_text(json.dumps(record,indent=2)+'\n')
print(str(len(names))+' fresh unique declarations audited, standard axioms only; '+str(len(closure))+' local source hashes bound.',flush=True)
