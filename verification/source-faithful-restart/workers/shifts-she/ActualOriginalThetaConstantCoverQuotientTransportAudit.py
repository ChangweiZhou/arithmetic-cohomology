from pathlib import Path
from datetime import datetime, timezone
import subprocess, os, re, hashlib, json
root=Path.cwd(); own=root/'verification/source-faithful-restart/workers/shifts-she'
module='ActualOriginalThetaConstantCoverQuotientTransport';ns='Iut.SourceFaithful.'+module
p=own/(module+'.lean');s=p.read_text();names=re.findall(r'^(?:def|theorem)\s+(\w+)',s,re.M);assert len(names)==5
assert not re.search(r'^\s*(?:axiom|sorry|admit)\b',s,re.M)
a=own/(module+'Audit.lean');a.write_text('import '+module+'\n'+''.join('#print axioms '+ns+'.'+n+'\n'for n in names))
env=dict(os.environ,LEAN_NUM_THREADS='2',XDG_CACHE_HOME=str(root/'.cache-home'),LEAN_PATH=str(own))
with a.with_suffix('.log').open('w')as f:r=subprocess.run(['lake','env','lean','--root='+str(own),'-Dwarn.sorry=true',str(a)],env=env,stdout=f,stderr=subprocess.STDOUT)
assert r.returncode==0,a.with_suffix('.log').read_text()
x=a.with_suffix('.log').read_text();ms=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",x)+[(n,'')for n in re.findall(r"'([^']+)' does not depend on any axioms",x)]
used={n:sorted(q.strip()for q in qs.split(',')if q.strip())for n,qs in ms};assert set(used)=={ns+'.'+n for n in names};assert all(set(q)<={'Classical.choice','propext','Quot.sound'}for q in used.values())
def h(q):return hashlib.sha256(q.read_bytes()).hexdigest()
rec={'verified_at':datetime.now(timezone.utc).isoformat(),'compile_passed':True,'audit_passed':True,'named_declarations':5,'axioms':used,'source_sha256':h(p),'olean_sha256':h(p.with_suffix('.olean')),'compile_log_sha256':h(p.with_suffix('.log')),'audit_sha256':h(a),'audit_log_sha256':h(a.with_suffix('.log')),'production_modified':False,'scope':'SAME actual GaloisPi1 closed subgroup and equal inertia sets: explicit identity-induced quotient equivalence, representative rule, canonical equality-transport and PROVED equality. Generic Galois fields only, no InitialTheta model or new source input. Literal old Genuine.pi1EquivC specialization is not yet claimed.'}
(own/(module+'Verification.json')).write_text(json.dumps(rec,indent=2)+'\n');print('PASS: new5 actual quotient transport declarations; standard axioms only',flush=True)
