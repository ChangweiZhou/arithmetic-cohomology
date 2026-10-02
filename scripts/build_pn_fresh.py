#!/usr/bin/env python3
"""Independently check the exact recovered PN-twist import closure, one Lean process at a time.
Run with: lake env python3 scripts/build_pn_fresh.py
Only matching post-recovery source/import/artifact receipts are reused on retries.
"""
import datetime,fcntl,hashlib,json,os,pathlib,re,subprocess,sys,time
from check_source import check,mask_comments_and_strings
from check_axioms import check as audit
root=pathlib.Path(__file__).resolve().parents[1];os.chdir(root)
(root/'.verification').mkdir(exist_ok=True)
lock=open(root/'.verification/pn-fresh.lock','w');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
out=root/'verification/iteration-2-fresh';(out/'logs').mkdir(parents=True,exist_ok=True);(out/'receipts').mkdir(exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
scan=check(root);(out/'SOURCE_SCAN.json').write_text(json.dumps(scan,indent=2)+'\n')
if not scan['passed']:raise RuntimeError('Forbidden source scan failed')
files={'.'.join(p.relative_to(root).with_suffix('').parts):p for p in (root/'RequestProject').rglob('*.lean')}
deps={n:set(re.findall(r'^\s*(?:public\s+)?import\s+(RequestProject\.[\w.]+)',mask_comments_and_strings(p.read_text()),re.M)) for n,p in files.items()}
frozen={n:sha(p) for n,p in files.items()};inputs={}
def input_hash(n):
 if n not in inputs:inputs[n]=hashlib.sha256((frozen[n]+'\n'+''.join(d+':'+input_hash(d)+'\n' for d in sorted(deps[n]))).encode()).hexdigest()
 return inputs[n]
order=[];seen=set()
def visit(n):
 if n in seen:return
 for d in sorted(deps[n]):visit(d)
 seen.add(n);order.append(n)
for name in ['LocalizedDegree','CoordinateFrame','LocalizationRestriction','IntersectionFrame','Audit','LocalAlgebraAudit','PNTwistFurtherRestriction','PNTwistP1Localization','PNTwistP1Regressions','PNTwistAudit']:visit('RequestProject.ProjectiveTwists.'+name)
for n in sorted(files):visit(n)
for n in order:input_hash(n)
env={**os.environ,'LEAN_NUM_THREADS':'1','OMP_NUM_THREADS':'1','OPENBLAS_NUM_THREADS':'1','MKL_NUM_THREADS':'1'}
result={'scope':'Post-recovery PN-twist local import closure; not a full original-project or comparator check','fresh_after_reset':True,'passed':False,'lean_version':subprocess.check_output(['lean','--version'],text=True).strip(),'mathlib_commit':subprocess.check_output(['git','-C',str(root/'.lake/packages/mathlib'),'rev-parse','HEAD'],text=True).strip(),'toolchain_sha256':sha(root/'lean-toolchain'),'manifest_sha256':sha(root/'lake-manifest.json'),'total':len(order),'modules':[],'external_comparator':'not_run'}
assert result['mathlib_commit']=='8f9d9cff6bd728b17a24e163c9402775d9e6a365'
assert result['toolchain_sha256']=='db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028'
assert result['manifest_sha256']=='116c6ef00aa899fb38c08c5e4c92c0e434d0e7f9d574fcb5d4d42cc90ffb07cb'
assert 'version 4.28.0' in result['lean_version']
def persist():
 (out/'CHECKS.json').write_text(json.dumps(result,indent=2)+'\n')
 (out/'SOURCE_HASHES.json').write_text(json.dumps({str(files[n].relative_to(root)):frozen[n] for n in order},indent=2)+'\n')
for i,n in enumerate(order,1):
 p=files[n];rel=p.relative_to(root);olean=root/'.lake/build/lib/lean'/rel.with_suffix('.olean');olean.parent.mkdir(parents=True,exist_ok=True)
 rp=out/'receipts'/(n+'.json');prior=json.loads(rp.read_text()) if rp.exists() else {}
 if prior.get('exit_code')==0 and prior.get('source_unchanged') and prior.get('source_sha256')==frozen[n] and prior.get('input_sha256')==inputs[n] and olean.exists() and prior.get('olean_sha256')==sha(olean) and ('#print axioms' not in p.read_text() or prior.get('axiom_audit',{}).get('passed') is True):
  result['modules'].append(prior);persist();print(f'[{i}/{len(order)}] Reusing matching fresh receipt {n}',flush=True);continue
 if sha(p)!=frozen[n]:raise RuntimeError('Source changed before compilation '+n)
 cmd=['lean','-j1','-DmaxRecDepth=4000','-DmaxErrors=10','-o',str(olean),'-i',str(olean.with_suffix('.ilean')),str(rel)]
 log=out/'logs'/(n+'.log');start=time.monotonic();print(f'[{i}/{len(order)}] Compiling {n}',flush=True)
 with log.open('w') as stream:
  proc=subprocess.Popen(cmd,env=env,stdout=stream,stderr=subprocess.STDOUT)
  while proc.poll() is None:
   heartbeat={'module':n,'pid':proc.pid,'supervisor_pid':os.getpid(),'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'seconds':time.monotonic()-start,'source_sha256':frozen[n]}
   try:
    raw=pathlib.Path(f'/proc/{proc.pid}/stat').read_text();stat=raw[raw.rfind(')')+2:].split();hz=os.sysconf('SC_CLK_TCK')
    heartbeat.update(child_state=stat[0],cpu_user_seconds=int(stat[11])/hz,cpu_system_seconds=int(stat[12])/hz,rss_pages=int(stat[21]),clock_ticks_per_second=hz)
    heartbeat['io']={k:int(val.strip()) for k,val in (line.split(':',1) for line in pathlib.Path(f'/proc/{proc.pid}/io').read_text().splitlines())}
   except (OSError,ValueError,IndexError) as exc:heartbeat['process_metrics_error']=str(exc)
   (root/'.verification/pn-fresh-current.json').write_text(json.dumps(heartbeat,indent=2)+'\n');time.sleep(5)
 row={'module':n,'source_sha256':frozen[n],'input_sha256':inputs[n],'source_unchanged':sha(p)==frozen[n],'exit_code':proc.returncode,'seconds':time.monotonic()-start,'command':cmd,'log':str(log.relative_to(out)),'checked_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'fresh_after_reset':True}
 if proc.returncode==0:row['olean_sha256']=sha(olean)
 if '#print axioms' in p.read_text():row['axiom_audit']=audit(p.read_text(),log.read_text())
 rp.write_text(json.dumps(row,indent=2)+'\n');result['modules'].append(row);persist()
 if proc.returncode or not row['source_unchanged'] or ('axiom_audit' in row and not row['axiom_audit']['passed']):
  print(log.read_text(),flush=True);print('FAILED '+n,flush=True);sys.exit(proc.returncode or 1)
 print('Checked '+n,flush=True)
result['passed']=all(sha(files[n])==frozen[n] for n in order) and sha(root/'lean-toolchain')==result['toolchain_sha256'] and sha(root/'lake-manifest.json')==result['manifest_sha256'];persist()
print('All '+str(len(order))+' scoped modules freshly checked. External comparator not run.',flush=True)
sys.exit(0 if result['passed'] else 1)
