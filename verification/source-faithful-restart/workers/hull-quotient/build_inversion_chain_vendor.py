#!/usr/bin/env python3
"""One-thread scoped compilation, exact genuine inversion-chain import closure only."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,subprocess,time,re
HERE=Path(__file__).resolve().parent;PROJECT=HERE.parents[3];VENDOR=HERE/'vendor/inversion-chain'
MANIFEST=HERE/'inversion-chain-vendor-manifest.json'
STATE=HERE/'inversion-chain-build-state.json'
def now():return datetime.now(timezone.utc).isoformat()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
manifest=json.loads(MANIFEST.read_text());manifest_hash=sha(MANIFEST)
lean=subprocess.check_output(['lake','env','which','lean'],cwd=PROJECT,text=True).strip()
paths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=PROJECT,text=True).strip().split(':')
paths=[x for x in paths if '/.lake/packages/formal-schemes/'not in x]
env=os.environ.copy();env.update(LEAN_PATH=':'.join([str(VENDOR)]+paths),LEAN_NUM_THREADS='1',XDG_CACHE_HOME=str(PROJECT/'.cache-home'))
records=[];start=time.time()
if STATE.exists():
 previous=json.loads(STATE.read_text())
 if previous['state'] in ['failed','running']:
  records=previous['records']
state={'state':'running','started_at':now(),'scope':'Only pinned 59-module corrected inversion-chain closure; no full lake build. Primary formal-scheme cache explicitly removed from LEAN_PATH. One Lean thread.','manifest_sha256':manifest_hash,'completed':len(records),'total':59,'records':records}
def save():
 state['updated_at']=now();STATE.write_text(json.dumps(state,indent=2)+'\n')
 runtime=PROJECT/'verification/source-faithful-restart/monitor/runtime/hull-quotient.json'
 report={'updated_at':now(),'state':'checking' if state['state']=='running' else 'waiting','phase':f"Gate A1: original formal domain {state['completed']}/59 — {state.get('current','')}",'summary':'Only the corrected inversion-chain dependencies needed for actual theta line gluing. Existing source/olean hashes are reused; no canonical theta identity is inferred from this build.','remaining':'A2 actual line gluing; A3 coherent root/actions; A4 native H monodromy; A5 all-label evaluation.','runner_pid':os.getpid() if state['state']=='running' else None}
 runtime.parent.mkdir(parents=True,exist_ok=True);tmp=runtime.with_suffix('.tmp');tmp.write_text(json.dumps(report,indent=2)+'\n');tmp.replace(runtime)
 p=HERE/'status.json';d=json.loads(p.read_text());d.update(state='running',phase=f"Scoped genuine inversion-chain dependency: {state['completed']}/59 compiled; {state.get('current','')}",summary='Actual algebraic overlap19 and completed overlap16 have fresh successful CLI/audits. Now reusing unchanged corrected original-source formal Tate-chain dependency in isolated cache, one thread.',remaining='Finish exact scoped dependency target, bind original actual complete adic integer base and parameter; source formal LOG cover/theta line/root torsor/Ind3/full marking remain open.',updated_at=now());p.write_text(json.dumps(d,indent=2)+'\n')
for i,r in enumerate(manifest['records']):
 m=r['module'];s=VENDOR/Path(m.replace('.','/')).with_suffix('.lean');o=s.with_suffix('.olean');log=s.with_suffix('.log')
 if sha(s)!=r['vendor_sha256']:raise RuntimeError('Vendor hash mismatch '+m)
 if i<len(records):
  prior=records[i]
  if prior['module']!=m or prior['source_sha256']!=sha(s) or prior['olean_sha256']!=sha(o):raise RuntimeError('Cached checked record mismatch '+m)
  continue
 state['current']=m;save()
 print(f'CHECK {i+1}/59 {m}',flush=True)
 t=time.time()
 with log.open('w')as f:
  result=subprocess.run([lean,'--root='+str(VENDOR),'-Dwarn.sorry=true',str(s),'-o',str(o)],cwd=PROJECT,env=env,stdout=f,stderr=subprocess.STDOUT)
 out=log.read_text()
 rec={'module':m,'returncode':result.returncode,'elapsed_seconds':round(time.time()-t,2),'source_sha256':sha(s),'log':str(log.relative_to(PROJECT))}
 if result.returncode or 'declaration uses' in out or 'error:' in out:
  state.update(state='failed',failure=rec);save();print(out[-16000:],flush=True);raise SystemExit(result.returncode or 1)
 rec['olean_sha256']=sha(o);records.append(rec);state['completed']=len(records);save()
 print(f'PASS {i+1}/59 {m} ({rec["elapsed_seconds"]}s)',flush=True)
state.update(state='completed',completed_at=now(),elapsed_seconds=round(time.time()-start,2));save()
print('PASS exact corrected inversion-chain dependency59; no original-source identification inferred',flush=True)
