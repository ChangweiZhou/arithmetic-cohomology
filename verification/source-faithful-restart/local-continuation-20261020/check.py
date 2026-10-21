"""Check chosen workers, filling only missing library artifacts, one Lean process at a time.

Existing external artifacts are reused, not certified afresh. Worker cache records bind
source and direct-import artifact hashes. No full/default Lake build is invoked.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, sys, time
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
SFR=HERE.parent
OUT=SFR/'.worker-build'
DIRS=[SFR/'workers'/d for d in ('shifts-she','hull-quotient','descent-ipl','volume-comparison')]+[SFR]
RECORD=HERE/os.environ.get('IUT_CHECK_RECORD', 'checks.json')
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def now(): return datetime.now(timezone.utc).isoformat()
def imports(p): return re.findall(r'^\s*(?:public\s+)?import\s+(\S+)',p.read_text(),re.M)
def main():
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
 seen={};failed_modules=set()
 def visit(m):
  if m in failed_modules: raise RuntimeError('Previously failed in this run: '+m)
  if m in seen:return seen[m]
  rel=Path(*m.split('.')).with_suffix('.lean');orel=rel.with_suffix('.olean')
  source=next((d/rel for d in DIRS if (d/rel).exists()),None)
  worker=source is not None
  if worker:
   root=source.parents[len(rel.parts)-1];output=OUT/orel
  else:
   for root,out in roots:
    if (out/orel).exists():
     seen[m]=out/orel;return seen[m]
   for root,out in roots:
    if (root/rel).exists():source=root/rel;output=out/orel;break
   else: raise RuntimeError('Unresolved import '+m)
  deps={i:sha(visit(i)) for i in imports(source)}
  key=hashlib.sha256(json.dumps({'source':sha(source),'dependencies':deps},sort_keys=True).encode()).hexdigest()
  previous=next((c for c in reversed(state['checks']) if c['module']==m and c.get('key')==key and c['exit_code']==0),None)
  # Adopt this session's focused, hash-matched checks instead of re-running them.
  if previous is None and output.exists():
   records=[]
   for rp in [HERE/'path-primitive-checks.json', HERE/'level-length-checks.json', HERE/'bridge-component-checks.json']:
    if rp != RECORD and rp.exists():
     records += [(rp, c) for c in json.loads(rp.read_text())['checks']]
   rp=SFR/'workers/shifts-she/LocalTemperedRationalPoint-check.json'
   if rp.exists(): records.append((rp, json.loads(rp.read_text())))
   for rp,c in records:
    if c['module']!=m or c['exit_code']!=0 or c.get('source_sha256')!=sha(source): continue
    if c.get('key',key)!=key or c.get('olean_sha256')!=sha(output): continue
    log=ROOT/c['log'] if 'log' in c else HERE/'logs'/(m+'.log')
    if not log.exists() or sha(log)!=c.get('log_sha256'): continue
    previous=dict(c,key=key,adopted_from=str(rp.relative_to(ROOT)),log_path=str(log.relative_to(ROOT)))
    state['checks'].append(previous);save();break
  if output.exists() and previous and sha(output)==previous.get('olean_sha256'):
   print('Reuse checked '+m,flush=True);seen[m]=output;return output
  output.parent.mkdir(parents=True,exist_ok=True);(HERE/'logs').mkdir(exist_ok=True)
  log=HERE/'logs'/(m+'.log')
  if log.exists():
   history=HERE/'logs/history';history.mkdir(exist_ok=True)
   archived=history/(m+'.'+sha(log)+'.log')
   if not archived.exists(): archived.write_bytes(log.read_bytes())
  library_options=[] if worker else ['-Dpp.unicode.fun=true','-DrelaxedAutoImplicit=false','-Dweak.linter.mathlibStandardSet=true','-DmaxSynthPendingDepth=3']
  cmd=[lean,'--root='+str(root),*library_options,'-DElab.async=false','-Dwarn.sorry=true',str(source),'-o',str(output)]
  print(('Worker ' if worker else 'Missing library ')+m,flush=True);started=time.monotonic()
  with log.open('w') as f:r=subprocess.run(cmd,cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT)
  text=log.read_text();rec={'module':m,'source':str(source.relative_to(ROOT)),'source_sha256':sha(source),'key':key,'command':cmd,'exit_code':r.returncode,'seconds':round(time.monotonic()-started,2),'log_sha256':sha(log),'finished_at':now()}
  if r.returncode==0:rec['olean_sha256']=sha(output)
  state['checks'].append(rec);save()
  axiom_groups=re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",text,re.S)
  unexpected={a.strip() for _,body in axiom_groups for a in body.split(',')
              if a.strip() and a.strip() not in {'propext','Classical.choice','Quot.sound'}}
  if r.returncode or re.search(r"declaration uses .sorry.|\bsorryAx\b",text) or unexpected:
   failed_modules.add(m)
   output.unlink(missing_ok=True);print(text[-9000:],flush=True);raise RuntimeError('Failed '+m)
  print('Passed '+m+' '+str(rec['seconds'])+'s',flush=True)
  seen[m]=output;return output
 keep_going='--keep-going' in sys.argv[1:]
 targets=[m for m in sys.argv[1:] if m!='--keep-going'];errors={};passed=[]
 for m in targets:
  try:visit(m);passed.append(m)
  except RuntimeError as e:
   errors[m]=str(e);print('Target did not pass: '+m+': '+str(e),flush=True)
   if not keep_going:raise
 state['targets']=targets;state['passed_targets']=passed;state['failed_targets']=errors
 if not errors:state['last_success_at']=now()
 save()
 if errors:raise RuntimeError('Failed targets: '+', '.join(errors))
 print('Requested targets passed.',flush=True)
if __name__=='__main__':main()
