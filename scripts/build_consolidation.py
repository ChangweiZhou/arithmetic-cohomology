#!/usr/bin/env python3
"""Scoped canonical integration DAG, with source/import/artifact-matched cache reuse.
Run under `lake env`; --jobs is a bounded number of Lean processes. No Lake update.
"""
import argparse,datetime,fcntl,hashlib,json,os,pathlib,re,shutil,subprocess,sys,time
from check_source import check,mask_comments_and_strings
from check_axioms import check as audit
ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=1);ap.add_argument('--import-cache',type=pathlib.Path);args=ap.parse_args()
assert 1<=args.jobs<=3
root=pathlib.Path(__file__).resolve().parents[1];os.chdir(root)
out=root/'verification/aristotle-consolidation';out.mkdir(parents=True,exist_ok=True)
state=root/'.verification';state.mkdir(exist_ok=True)
lock=open(state/'consolidation.lock','a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
for n in ['receipts','logs']:(out/n).mkdir(exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
scan=check(root);(out/'SOURCE_SCAN.json').write_text(json.dumps(scan,indent=2)+'\n')
assert scan['passed'],scan
files={'.'.join(p.relative_to(root).with_suffix('').parts):p for p in (root/'RequestProject').rglob('*.lean')}
deps={n:set(re.findall(r'^\s*(?:public\s+)?import\s+(RequestProject\.[\w.]+)',mask_comments_and_strings(p.read_text()),re.M)) for n,p in files.items()}
frozen={n:sha(p) for n,p in files.items()};inputs={}
def ih(n):
 if n not in inputs:inputs[n]=hashlib.sha256((frozen[n]+'\n'+''.join(d+':'+ih(d)+'\n' for d in sorted(deps[n]))).encode()).hexdigest()
 return inputs[n]
order=[];seen=set()
def visit(n):
 if n in seen:return
 for d in sorted(deps[n]):visit(d)
 seen.add(n);order.append(n)
for n in ['RequestProject.ProjectiveTwists.PNTwistMultiplicationAudit','RequestProject.Projective.ConsolidationAudit']:
 visit(n)
for n in sorted(files):visit(n)
for n in order:ih(n)
cache_dirs=[out/'receipts',root.parent/'arithmetic-recovered/verification/iteration-2-fresh/receipts']
result={'scope':'Canonical Aristotle integration import closure; unchanged baseline checks retain their prior validity','passed':False,'lean_version':subprocess.check_output(['lean','--version'],text=True).strip(),'mathlib_commit':subprocess.check_output(['git','-C',str(root/'.lake/packages/mathlib'),'rev-parse','HEAD'],text=True).strip(),'toolchain_sha256':sha(root/'lean-toolchain'),'manifest_sha256':sha(root/'lake-manifest.json'),'total':len(order),'jobs':args.jobs,'modules':[]}
assert result['mathlib_commit']=='8f9d9cff6bd728b17a24e163c9402775d9e6a365'
assert result['toolchain_sha256']=='db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028'
assert result['manifest_sha256']=='116c6ef00aa899fb38c08c5e4c92c0e434d0e7f9d574fcb5d4d42cc90ffb07cb'
assert 'version 4.28.0' in result['lean_version']
def dump(path,x):
 temp=path.with_suffix(path.suffix+'.tmp');temp.write_text(json.dumps(x,indent=2)+'\n');temp.replace(path)
def persist():
 dump(out/'CHECKS.json',result);dump(out/'SOURCE_HASHES.json',{str(files[n].relative_to(root)):frozen[n] for n in order})
def artifact(n):return root/'.lake/build/lib/lean'/pathlib.Path(*n.split('.')).with_suffix('.olean')
done=set();pending=[];failed=False;active={};env={**os.environ,'LEAN_NUM_THREADS':'1','OMP_NUM_THREADS':'1','OPENBLAS_NUM_THREADS':'1','MKL_NUM_THREADS':'1'}
cache_enabled=False;cache_manifest=None;cache_floor=2684354560;last_metrics={}
def mem_available():
 return int(dict(x.split(':',1) for x in pathlib.Path('/proc/meminfo').read_text().splitlines())['MemAvailable'].split()[0])*1024
if args.import_cache:
 assert args.jobs==1, 'Import-cache trial is single-compiler only'
 assert args.import_cache.parent==pathlib.Path('/tmp') and args.import_cache.name=='arithmetic-mathlib-exported-8f9d9cff'
 cache_manifest=json.loads((args.import_cache/'MANIFEST.json').read_text())
 assert cache_manifest['mathlib_commit']==result['mathlib_commit'] and cache_manifest['lean_version']=='4.28.0'
 assert mem_available()>cache_floor and shutil.disk_usage('/tmp').free>1610612736
 cache_enabled=True
 result['import_cache_trial']={k:v for k,v in cache_manifest.items() if k!='files'}
 result['import_cache_trial']['manifest_sha256']=sha(args.import_cache/'MANIFEST.json')
 result['import_cache_trial']['scope']='Byte-identical exported .olean copies; original private parts, toolchain, and proof sources unchanged'
def compiler_env():
 global cache_enabled
 e=dict(env)
 if cache_enabled and (mem_available()<cache_floor or shutil.disk_usage('/tmp').free<1610612736):
  cache_enabled=False
  result['import_cache_trial']['disabled_at_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
  result['import_cache_trial']['disabled_reason']='MemAvailable fell below 2.5 GiB; default imports restored'
  # The cache may be shared by another supervised Lean job. Only its owner may
  # remove it after every consumer has drained; falling back never deletes it.
  result['import_cache_trial']['cleanup_pending']='Shared cache retained pending coordinated consumer drain'
  (state/'stop_after_current').write_text('Shared import-cache memory/disk floor reached; await coordinated cleanup before resuming\n')
  print('PAUSED: shared import-cache safety floor reached; no new compiler dispatched',flush=True)
  return None
 if cache_enabled:e['LEAN_PATH']=str(args.import_cache)+os.pathsep+e.get('LEAN_PATH','')
 return e

for n in order:
 o=artifact(n);hit=None
 for d in cache_dirs:
  p=d/(n+'.json')
  if not p.exists():continue
  x=json.loads(p.read_text())
  if x.get('exit_code')==0 and x.get('source_unchanged') and x.get('source_sha256')==frozen[n] and x.get('input_sha256')==inputs[n] and o.exists() and x.get('olean_sha256')==sha(o) and ('#print axioms' not in files[n].read_text() or x.get('axiom_audit',{}).get('passed') is True):hit=x;break
 if hit:
  done.add(n);row={**hit,'cache_reused_from':str(p.relative_to(root.parent))};result['modules'].append(row)
  source_log=p.parent.parent/hit['log'];target_log=out/hit['log']
  if source_log.resolve()!=target_log.resolve():shutil.copy2(source_log,target_log)
  dump(out/'receipts'/(n+'.json'),row)
 else:pending.append(n)
persist();print(f'{len(done)}/{len(order)} exact source/import/artifact-matched receipts reused; {len(pending)} required artifact/proof checks remain.',flush=True)
while pending or active:
 while not failed and len(active)<args.jobs and not (state/'stop_after_current').exists():
  ready=next((n for n in pending if deps[n]<=done),None)
  if ready is None:break
  n=ready;pending.remove(n);p=files[n];o=artifact(n);o.parent.mkdir(parents=True,exist_ok=True)
  if sha(p)!=frozen[n]:raise RuntimeError('Source changed before compilation '+n)
  log=out/'logs'/(n+'.log');stream=log.open('w');cmd=['lean','-j1','-DmaxRecDepth=4000','-DmaxErrors=10','-o',str(o),'-i',str(o.with_suffix('.ilean')),str(p.relative_to(root))]
  run_env=compiler_env()
  if run_env is None:
   pending.insert(0,n);stream.close();break
  proc=subprocess.Popen(cmd,env=run_env,stdout=stream,stderr=subprocess.STDOUT);active[n]=(proc,stream,time.monotonic(),cmd,log,cache_enabled)
  print('Compiling '+n,flush=True)
 heartbeat={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'supervisor_pid':os.getpid(),'completed':len(done),'total':len(order),'pending':len(pending),'failed':failed,'active':[]}
 for n,(proc,stream,start,cmd,log,used_cache) in list(active.items()):
  rc=proc.poll()
  if rc is None:
   h={'module':n,'pid':proc.pid,'seconds':time.monotonic()-start,'import_cache_used':used_cache,'mem_available_bytes':mem_available()}
   try:
    raw=pathlib.Path(f'/proc/{proc.pid}/stat').read_text();s=raw[raw.rfind(')')+2:].split();hz=os.sysconf('SC_CLK_TCK');h.update(state=s[0],cpu_user_seconds=int(s[11])/hz,cpu_system_seconds=int(s[12])/hz,rss_pages=int(s[21]),minor_faults=int(s[7]),major_faults=int(s[9]));h['io']={k:int(v.strip()) for k,v in (x.split(':',1) for x in pathlib.Path(f'/proc/{proc.pid}/io').read_text().splitlines())}
   except (OSError,ValueError,IndexError) as e:h['metrics_error']=str(e)
   if 'io' in h:h['io_sample_seconds']=h['seconds']
   last_metrics[n]={**last_metrics.get(n,{}),**h};heartbeat['active'].append(h);continue
  stream.close();del active[n]
  row={'module':n,'source_sha256':frozen[n],'input_sha256':inputs[n],'source_unchanged':sha(files[n])==frozen[n],'exit_code':rc,'seconds':time.monotonic()-start,'command':cmd,'log':str(log.relative_to(out)),'checked_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'fresh_after_reset':True,'import_cache_used':used_cache}
  if n in last_metrics:row['last_process_metrics']=last_metrics[n]
  if used_cache:row['import_cache_manifest_sha256']=result['import_cache_trial']['manifest_sha256']
  if rc==0:row['olean_sha256']=sha(artifact(n))
  if '#print axioms' in files[n].read_text():row['axiom_audit']=audit(files[n].read_text(),log.read_text())
  dump(out/'receipts'/(n+'.json'),row);result['modules'].append(row)
  if rc or not row['source_unchanged'] or ('axiom_audit' in row and not row['axiom_audit']['passed']):
   failed=True;print('FAILED '+n+'\n'+log.read_text(),flush=True)
  else:done.add(n);print('Checked '+n,flush=True)
  persist()
 heartbeat.update(completed=len(done),pending=len(pending),failed=failed)
 dump(state/'consolidation-current.json',heartbeat)
 with (out/'PERFORMANCE_SAMPLES.jsonl').open('a') as perf:perf.write(json.dumps(heartbeat)+'\n')
 if not active:
  if failed:break
  if (state/'stop_after_current').exists():print('Paused after active checks; all successful receipts retained.',flush=True);break
  if pending and not any(deps[n]<=done for n in pending):raise RuntimeError('Unresolved dependency DAG')
 if active:time.sleep(5)
result['passed']=not pending and not failed and all(sha(files[n])==frozen[n] for n in order) and sha(root/'lean-toolchain')==result['toolchain_sha256'] and sha(root/'lake-manifest.json')==result['manifest_sha256'];persist()
dump(state/'consolidation-current.json',{'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'supervisor_pid':os.getpid(),'completed':len(done),'total':len(order),'pending':len(pending),'failed':failed,'active':[],'terminal':True,'passed':result['passed']})
print(f'{len(done)}/{len(order)} completed; passed={result["passed"]}',flush=True)
sys.exit(0 if result['passed'] else 1)
