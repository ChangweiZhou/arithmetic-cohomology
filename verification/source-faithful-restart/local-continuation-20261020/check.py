"""Check chosen workers, filling only missing library artifacts, one Lean process at a time.

Existing external artifacts are reused, not certified afresh. Worker cache records bind
source, direct-import artifact, toolchain, manifest, and option hashes. Logs must
match and pass before cache reuse. Legacy records remain evidence, not reusable
cache certificates. --historical-deps explicitly permits hash-matched historical
worker artifacts as dependencies only; it does not recertify their build context.
Each invocation dispatches exactly one target. POSIX flock locks serialize shared
artifact writers across lanes; evidence is reloaded after acquiring ownership.
The compiler inherits its artifact lock so a killed driver cannot release it
while Lean is still writing. Separate record files permit independent lanes;
a record-file lock rejects two concurrent owners. No full/default Lake build is invoked.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, shutil, subprocess, sys, time, fcntl
from contextlib import contextmanager
from audit import record_files, latest_records, log_problems, record_log
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
SFR=HERE.parent
OUT=SFR/'.worker-build'
DIRS=[SFR/'workers'/d for d in ('shifts-she','hull-quotient','descent-ipl','volume-comparison')]+[SFR]
RECORD=HERE/os.environ.get('IUT_CHECK_RECORD', 'checks.json')
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def now(): return datetime.now(timezone.utc).isoformat()
def code_only(text):
 # Diagnostic lexer, not a substitute for Lean parsing. Preserve line boundaries.
 out=[]; i=0; depth=0; string=False
 while i<len(text):
  c=text[i]; pair=text[i:i+2]
  if depth:
   if pair=='/-': depth+=1;out.extend('  ');i+=2;continue
   if pair=='-/': depth-=1;out.extend('  ');i+=2;continue
   out.append('\n' if c=='\n' else ' ')
  elif string:
   if c=='\\' and i+1<len(text):out.extend('  ');i+=2;continue
   if c=='"':string=False
   out.append('\n' if c=='\n' else ' ')
  elif pair=='/-':depth=1;out.extend('  ');i+=2;continue
  elif pair=='--':
   end=text.find('\n',i)
   if end<0:out.extend(' '*(len(text)-i));break
   out.extend(' '*(end-i));i=end;continue
  elif c=='"':string=True;out.append(' ')
  else:out.append(c)
  i+=1
 return ''.join(out)
def imports(p):
 result=[]
 for line in code_only(p.read_text()).splitlines():
  match=re.match(r'^\s*(?:public\s+|private\s+)?import\s+(.*)$',line)
  if match: result.extend(match.group(1).split())
 return result
def worker_source(m):
 rel=Path(*m.split('.')).with_suffix('.lean')
 paths=[d/rel for d in DIRS if (d/rel).is_file()]
 if len(paths)>1:raise RuntimeError('Ambiguous worker module '+m)
 return paths[0] if paths else None
def preflight(targets):
 if not targets:raise RuntimeError('At least one worker target is required')
 active=[];done=set()
 def visit(m,required=False):
  if not re.fullmatch(r"[^\W\d]\w*(?:\.[^\W\d]\w*)*",m):raise RuntimeError('Invalid module name '+m)
  if m in active:raise RuntimeError('Worker import cycle: '+' -> '.join(active+[m]))
  if m in done:return
  p=worker_source(m)
  if p is None:
   if required or ('.' not in m and m.startswith(('Actual','Source','Local'))):
    raise RuntimeError('Missing worker source '+m)
   return
  active.append(m)
  for dep in imports(p):visit(dep)
  active.pop();done.add(m)
 for target in targets:visit(target,True)
 return done
def cache_usable(record,source,output,key):
 if not record or record.get('key')!=key or record.get('exit_code')!=0 or record.get('accepted') is not True:return False
 if record.get('source_sha256')!=sha(source) or not output.is_file() or record.get('olean_sha256')!=sha(output):return False
 try:log=record_log(ROOT,HERE,record)
 except (ValueError,KeyError):return False
 return log.is_file() and sha(log)==record.get('log_sha256') and not log_problems(log.read_text())
def historical_dependency_usable(record,source,output,key,is_target=False):
 # Historical evidence is permitted only as a dependency, never as a new cache certificate.
 if is_target or not record or record.get('context') or record.get('key')!=key:return False
 if record.get('exit_code')!=0 or record.get('accepted') is False:return False
 if record.get('source_sha256')!=sha(source) or not output.is_file() or record.get('olean_sha256')!=sha(output):return False
 try:log=record_log(ROOT,HERE,record)
 except (ValueError,KeyError):return False
 return log.is_file() and sha(log)==record.get('log_sha256') and not log_problems(log.read_text())
def progress_event(state, phase):
 worker=os.environ.get('IUT_MONITOR_WORKER')
 if worker not in {'shifts-she','hull-quotient','volume-comparison'}:return
 directory=SFR/'monitor/runtime';directory.mkdir(parents=True,exist_ok=True)
 path=directory/(worker+'.json')
 try:report=json.loads(path.read_text()) if path.exists() else {}
 except (ValueError,OSError):report={}
 report.update(updated_at=now(),state=state,phase=phase,runner_pid=os.getpid())
 temp=path.with_suffix('.'+str(os.getpid())+'.tmp')
 temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(path)

@contextmanager
def artifact_lock(output, blocking=True):
 # Never unlink lock files: all processes must flock the same inode.
 directory=SFR/'.check-locks';directory.mkdir(parents=True,exist_ok=True)
 name=hashlib.sha256(str(Path(output).resolve()).encode()).hexdigest()+'.lock'
 with (directory/name).open('a+') as handle:
  try:fcntl.flock(handle,fcntl.LOCK_EX | (0 if blocking else fcntl.LOCK_NB))
  except BlockingIOError:raise RuntimeError('Another checker owns record '+str(output))
  try:yield handle
  finally:fcntl.flock(handle,fcntl.LOCK_UN)

def main():
 # A runner cannot advance silently into another lane's next target.
 args=[m for m in sys.argv[1:] if m not in {'--keep-going','--historical-deps'}]
 preflight(args)
 if len(args)!=1:raise RuntimeError('Dispatch exactly one target per checker process')
 with artifact_lock(RECORD,blocking=False):
  progress_event('checking','Starting targeted check')
  try:run_target()
  except BaseException:
   progress_event('needs_input','Check stopped; inspect saved diagnostics')
   raise
  else:progress_event('waiting','Target passed; awaiting next proof/check transition')

def run_target():
 keep_going='--keep-going' in sys.argv[1:]
 historical_dependencies='--historical-deps' in sys.argv[1:]
 targets=[m for m in sys.argv[1:] if m not in {'--keep-going','--historical-deps'}]
 preflight(targets)
 lean=subprocess.check_output(['lake','env','which','lean'],cwd=ROOT,text=True).strip()
 paths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=ROOT,text=True).strip().split(':')
 roots=[]
 for x in paths:
  p=Path(x); source=Path(x.split('/.lake/build/lib/lean')[0]) if '/.lake/build/lib/lean' in x else p
  roots.append((source,p))
 env=dict(os.environ,LEAN_PATH=str(OUT)+':'+':'.join(paths),LEAN_NUM_THREADS='1')
 state=json.loads(RECORD.read_text()) if RECORD.exists() else {'scope':'Targeted local continuation; existing external artifacts reused','checks':[]}
 def save():
  t=RECORD.with_suffix('.json.tmp');t.write_text(json.dumps(state,indent=2)+'\n');t.replace(RECORD)
 context={'schema':2,'lean_sha256':sha(lean),'toolchain':sha(ROOT/'lean-toolchain'),'manifest':sha(ROOT/'lake-manifest.json')}
 seen={};failed_modules=set();active=[]
 def visit(m):
  if m in failed_modules: raise RuntimeError('Previously failed in this run: '+m)
  if m in seen:return seen[m]
  if m in active:raise RuntimeError('Import cycle: '+' -> '.join(active+[m]))
  active.append(m)
  rel=Path(*m.split('.')).with_suffix('.lean');orel=rel.with_suffix('.olean')
  source=worker_source(m)
  worker=source is not None
  if worker:
   root=source.parents[len(rel.parts)-1];output=OUT/orel
  else:
   for root,out in roots:
    with artifact_lock(out/orel):
     if (out/orel).exists():
      seen[m]=out/orel;active.pop();return seen[m]
   for root,out in roots:
    if (root/rel).exists():source=root/rel;output=out/orel;break
   else: raise RuntimeError('Unresolved import '+m)
  deps={i:sha(visit(i)) for i in imports(source)}
  progress_event('checking','Waiting for ownership: '+m)
  with artifact_lock(output) as module_lock:
   # A waiting lane must re-read evidence after the owner finishes.
   if not worker and output.exists():
    seen[m]=output;active.pop();return output
   state.update(json.loads(RECORD.read_text()) if RECORD.exists() else {})
   library_options=[] if worker else ['-Dpp.unicode.fun=true','-DrelaxedAutoImplicit=false','-Dweak.linter.mathlibStandardSet=true','-DmaxSynthPendingDepth=3']
   options=[*library_options,'-DElab.async=false','-Dwarn.sorry=true','-DmaxErrors=12']
   key=hashlib.sha256(json.dumps({'source':sha(source),'dependencies':deps,'context':context,'options':options},sort_keys=True).encode()).hexdigest()
   records=list(state['checks'])
   for rp in record_files(HERE):
    if rp!=RECORD and rp.exists():
     payload=json.loads(rp.read_text());records.extend(payload.get('checks',[payload]))
   previous=latest_records([c for c in records if c['module']==m]).get(m)
   if cache_usable(previous,source,output,key):
    print('Reuse checked '+m,flush=True);seen[m]=output;active.pop();return output
   legacy_key=hashlib.sha256(json.dumps({'source':sha(source),'dependencies':deps},sort_keys=True).encode()).hexdigest()
   if historical_dependencies and worker and historical_dependency_usable(previous,source,output,legacy_key,m in targets):
    print('Reuse historical dependency '+m+' (context not recertified)',flush=True)
    state.setdefault('historical_dependency_reuse',[]).append({'module':m,'source_sha256':sha(source),'olean_sha256':sha(output),'historical_key':legacy_key,'historical_finished_at':previous.get('finished_at',previous.get('completed_at')),'observed_at':now(),'scope':'Existing dependency artifact only; build context not recertified'})
    save();seen[m]=output;active.pop();return output
   if shutil.disk_usage(ROOT).free<=5*1024**3:
    raise RuntimeError('Build would violate the 5 GiB free-disk safety floor')
   output.parent.mkdir(parents=True,exist_ok=True);(HERE/'logs').mkdir(exist_ok=True)
   log=HERE/'logs'/(m+'.log')
   if log.exists():
    history=HERE/'logs/history';history.mkdir(exist_ok=True)
    archived=history/(m+'.'+sha(log)+'.log')
    if not archived.exists(): archived.write_bytes(log.read_bytes())
   cmd=[lean,'--root='+str(root),*options,str(source),'-o',str(output)]
   progress_event('checking','Compiling '+m)
   print(('Worker ' if worker else 'Missing library ')+m,flush=True);started=time.monotonic()
   with log.open('w') as f:r=subprocess.run(cmd,cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT,pass_fds=(module_lock.fileno(),))
   text=log.read_text();rec={'module':m,'source':str(source.relative_to(ROOT)),'source_sha256':sha(source),'key':key,'command':cmd,'exit_code':r.returncode,'seconds':round(time.monotonic()-started,2),'log_sha256':sha(log),'finished_at':now()}
   rec['accepted']=r.returncode==0 and output.is_file() and not log_problems(text)
   rec['log_path']=str(log.relative_to(ROOT));rec['context']=context;rec['options']=options
   if rec['accepted']:rec['olean_sha256']=sha(output)
   state['checks'].append(rec);save()
   if not rec['accepted']:
    failed_modules.add(m)
    output.unlink(missing_ok=True);print(text[-9000:],flush=True);raise RuntimeError('Failed '+m)
   print('Passed '+m+' '+str(rec['seconds'])+'s',flush=True)
   seen[m]=output;active.pop();return output
 errors={};passed=[]
 for m in targets:
  try:visit(m);passed.append(m)
  except RuntimeError as e:
   active.clear()
   errors[m]=str(e);print('Target did not pass: '+m+': '+str(e),flush=True)
   if not keep_going:raise
 state['targets']=targets;state['passed_targets']=passed;state['failed_targets']=errors
 if not errors:state['last_success_at']=now()
 save()
 if errors:raise RuntimeError('Failed targets: '+', '.join(errors))
 print('Requested targets passed.',flush=True)
if __name__=='__main__':main()
