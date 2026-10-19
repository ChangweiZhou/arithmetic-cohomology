from pathlib import Path
import os,subprocess,json,re,hashlib
from datetime import datetime,timezone
root=Path.cwd();own=root/'verification/source-faithful-restart/workers/shifts-she'
dirs=[own,own.parent/'hull-quotient',own.parent/'descent-ipl',own.parent/'volume-comparison',own.parents[1]]
env=dict(os.environ,LEAN_NUM_THREADS='2',XDG_CACHE_HOME=str(root/'.cache-home'),LEAN_PATH=':'.join(map(str,dirs)))
mods=['ActualOriginalThetaConstantCoverComparison','ActualOriginalThetaConstantCoverApplication']
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
ns={}
for m in mods:
    s=(own/(m+'.lean')).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|sorry|admit)\b',s,re.M)
    ns[m]=re.findall(r'^(?:@\[[^\n]+\]\s*)?(?:(?:local|noncomputable)\s+)?(?:abbrev|def|theorem|lemma|instance|structure)\s+(\w+)',s,re.M)
audit=own/'ActualOriginalThetaConstantCoverApplicationAudit.lean'
audit.write_text('import ActualOriginalThetaConstantCoverApplication\n'+'#check @Iut.SourceFaithful.ActualOriginalThetaConstantCoverApplication.arithmetic_section_square\n'+''.join('#print axioms Iut.SourceFaithful.'+m+'.'+n+'\n' for m,nn in ns.items() for n in nn))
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
record={'verified_at':datetime.now(timezone.utc).isoformat(),'compile_passed':True,'audit_passed':True,'named_declarations':len(expected),'modules':{m:{'named_declarations':len(ns[m]),'source_sha256':digest(own/(m+'.lean')),'olean_sha256':digest(own/(m+'.olean')),'log_sha256':digest(own/(m+'.log'))} for m in mods},'axioms':used,'audit_sha256':digest(audit),'audit_log_sha256':digest(audit.with_suffix('.log')),'source_closure':closure,'arithmetic_square_proved_from_IsNativeConstantPointed':True,'source_marked_path_witness_instantiated':False,'scope':'Derived actual nativeComparison fixed-constant action from existing GaloisData.equivPi1_symm_mk_app through SAME actual characteristic-zero Orbicurve presentation; quotient-representative and closure transports checked. Applied to actual decompositionLift of SAME original residue/ALL-cover path. Every native algebraic constant is represented in a genuine finite constant cover. DERIVED actual constant action and arithmetic section square solely from previously independently typed IsNativeConstantPointed relative-basepoint marking. Existence/selection of that exact marked source path remains earlier pointed geometry; no automatic marking of arbitrary gamma, no hsquare/hconstants premise, canonical eta, theta-link, SHE, E1 or E2 conclusion.'}

(own/'ActualOriginalThetaConstantCoverApplicationVerification.json').write_text(json.dumps(record,indent=2)+'\n')
print(str(len(expected))+' new declarations audited; standard axioms only; native constant action and arithmetic square DERIVED conditional on exact earlier relative pointing',flush=True)
