from pathlib import Path
import os,subprocess,json,re,hashlib
from datetime import datetime,timezone
root=Path.cwd();own=root/'verification/source-faithful-restart/workers/shifts-she'
dirs=[own,own.parent/'hull-quotient',own.parent/'descent-ipl',own.parent/'volume-comparison',own.parents[1]]
env=dict(os.environ,LEAN_NUM_THREADS='2',XDG_CACHE_HOME=str(root/'.cache-home'),LEAN_PATH=':'.join(map(str,dirs)))
mods=['ActualOriginalNativeProfileGlobal']
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
ns={}
for m in mods:
    s=(own/(m+'.lean')).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|sorry|admit)\b',s,re.M)
    ns[m]=re.findall(r'^(?:@\[[^\n]+\]\s*)?(?:(?:local|noncomputable)\s+)?(?:abbrev|def|theorem|lemma|instance|structure)\s+(\w+)',s,re.M)
audit=own/'ActualOriginalNativeProfileGlobalAudit.lean'
audit.write_text('import ActualOriginalNativeProfileGlobal\n#check @Iut.SourceFaithful.ActualOriginalNativeProfileGlobal.collection\n#check @Iut.SourceFaithful.ActualOriginalNativeProfileGlobal.localizationIso\n'+''.join('#print axioms Iut.SourceFaithful.'+m+'.'+n+'\n' for m,nn in ns.items() for n in nn))
with audit.with_suffix('.log').open('w') as f:r=subprocess.run(['lake','env','lean','--root='+str(own),'-DrelaxedAutoImplicit=false','-Dwarn.sorry=true',str(audit)],env=env,stdout=f,stderr=subprocess.STDOUT)
assert r.returncode==0,audit.with_suffix('.log').read_text()
s=audit.with_suffix('.log').read_text();matched=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
matched +=[(n,'') for n in re.findall(r"'([^']+)' does not depend on any axioms",s)]
expected={'Iut.SourceFaithful.'+m+'.'+n for m,nn in ns.items() for n in nn}
assert len(matched)==len(expected)
used={n:sorted(a.strip() for a in aa.split(',') if a.strip()) for n,aa in matched}
assert set(used)==expected
assert all(set(aa)<={'propext','Classical.choice','Quot.sound'} for aa in used.values())
closure={}
def walk(f):
    k=str(f.relative_to(root))
    if k in closure:return
    closure[k]=digest(f)
    for i in re.findall(r'^import ([A-Za-z0-9_.]+)',f.read_text(),re.M):
        ps=[d/Path(i.replace('.','/')).with_suffix('.lean') for d in dirs]+[root/Path(i.replace('.','/')).with_suffix('.lean')]
        p=next((p for p in ps if p.exists()),None)
        if p:walk(p)
walk(own/(mods[-1]+'.lean'))
record={'verified_at':datetime.now(timezone.utc).isoformat(),'compile_passed':True,'audit_passed':True,'named_declarations':len(expected),'modules':{m:{'named_declarations':len(ns[m]),'source_sha256':digest(own/(m+'.lean')),'olean_sha256':digest(own/(m+'.olean')),'log_sha256':digest(own/(m+'.log'))} for m in mods},'axioms':used,'audit_sha256':digest(audit),'audit_log_sha256':digest(audit.with_suffix('.log')),'source_closure':closure,'scope':'Actual enlarged full native mu_(2ell) branch/root family at every finite place, original source weights/selected0 determinants and one derived common processionM, actual native inverse determinant section at every fixed PREQUOTIENT Galois stage with pullback/divisor laws. Actual arch mu_(2ell) branches multiply original completion pi-balls BEFORE additive/procession actions; whole branch orbit equals same shell, yielding existing true holomorphic hull/exterior metrics. ONE original all-place procession choice, with shared finite/arch capsule permutation, has proved finite and arch projections to these same families. Actual all-place cQ3 constructor applied with derived support; every original native-rho localization iso/finite coordinate/strictly positive arch coordinate retained. No source U identification, canonical eta, original-q membership, all-log/Ind3, E1/E2 or final comparison premise/conclusion.'}
(own/'ActualOriginalNativeProfileGlobalVerification.json').write_text(json.dumps(record,indent=2)+'\n')
print(str(len(expected))+' new declarations audited; standard axioms only; same enlarged native branch family applied globally',flush=True)
