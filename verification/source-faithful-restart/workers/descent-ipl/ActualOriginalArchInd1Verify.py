from pathlib import Path
import re,json,hashlib,subprocess,os,datetime,sys
root=Path.cwd();base=root/'verification/source-faithful-restart/workers/descent-ipl'
modules=['ActualOriginalArchInd1','ActualOriginalArchInd1Native','ActualOriginalArchInd1Tensor','ActualOriginalArchInd1Global']
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
bindings={m:{'source_sha256':digest(base/(m+'.lean')),'olean_sha256':digest(base/(m+'.olean'))} for m in modules}
search_roots=[root/'verification/source-faithful-restart'/d for d in ['workers/descent-ipl','workers/volume-comparison','workers/shifts-she','workers/hull-quotient','']]+[root]
trusted_prefixes=('Mathlib','Init','Lean','Std','Batteries','Aesop','Qq','Plausible','ImportGraph','ProofWidgets','Cli','LeanSearchClient','TateCurvesTheta')
graph={};trusted=set();unresolved=set()
def visit(m):
 if m in graph:return
 if m.split('.')[0] in trusted_prefixes:trusted.add(m);return
 relative=Path(*m.split('.'))
 source=next((folder/relative.with_suffix('.lean') for folder in search_roots if (folder/relative.with_suffix('.lean')).exists()),None)
 if source is None:unresolved.add(m);return
 cache=next((folder/relative.with_suffix('.olean') for folder in search_roots+[root/'.lake/build/lib/lean'] if (folder/relative.with_suffix('.olean')).exists()),None)
 imports=[]
 for line in source.read_text().splitlines():
  match=re.match(r'^\s*(?:public\s+)?import\s+(.+)$',line)
  if match:imports.extend(match.group(1).split('--')[0].split())
 graph[m]={'source':str(source),'source_sha256':digest(source),'olean':str(cache) if cache else None,'olean_sha256':digest(cache) if cache else None,'imports':imports}
 for imported in imports:visit(imported)
for m in modules:visit(m)
pattern=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|local)\s+)?(?:def|abbrev|theorem|lemma|instance|structure)\s+([^\s(:\n]+)',re.M)
names=[]
for m in modules:
 for n in pattern.findall((base/(m+'.lean')).read_text()):
  if n!=':':names.append('Iut.SourceFaithful.'+m+'.'+n)
audit=base/'ActualOriginalArchInd1Audit.lean'
audit.write_text('\n'.join('import '+m for m in modules)+'\n\n'+'\n'.join('#print axioms '+n for n in names)+'\n')
env=os.environ.copy();env['LEAN_NUM_THREADS']='1';env['XDG_CACHE_HOME']=str(root/'.cache-home');env['LEAN_PATH']=':'.join(str(root/'verification/source-faithful-restart'/p) for p in ['workers/descent-ipl','workers/volume-comparison','workers/shifts-she','workers/hull-quotient',''])
cmd=['lake','env','lean','--root='+str(base),'-DrelaxedAutoImplicit=false','-Dwarn.sorry=true',str(audit)]
log=base/'ActualOriginalArchInd1Audit.log'
if '--reuse-audit-log' in sys.argv:
 from types import SimpleNamespace
 prior=json.loads((base/'ActualOriginalArchInd1Verification.json').read_text())
 assert prior['audit_sha256']==digest(audit) and prior['declarations']==names and prior['command']==cmd
 assert prior['bindings']==bindings
 for m,d in prior.get('project_import_graph',{}).items():
  assert graph[m]['source_sha256']==d['source_sha256'] and graph[m]['olean_sha256']==d['olean_sha256']
 r=SimpleNamespace(returncode=prior['exit_code'])
else:
 with log.open('w') as f:r=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,env=env)
output=log.read_text();allowed={'propext','Classical.choice','Quot.sound'};found=set()
for block in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',output,re.S):found.update(x.strip() for x in block.split(',') if x.strip())
unchanged=all(bindings[m]['source_sha256']==digest(base/(m+'.lean')) and bindings[m]['olean_sha256']==digest(base/(m+'.olean')) for m in modules)
dependency_unchanged=all(d['source_sha256']==digest(Path(d['source'])) and (not d['olean'] or d['olean_sha256']==digest(Path(d['olean']))) for d in graph.values())
cache_fresh=all((base/(m+'.olean')).stat().st_mtime_ns >= (base/(m+'.lean')).stat().st_mtime_ns for m in modules)
compile_logs={m:{'sha256':digest(base/(m+'.log')),'empty':not (base/(m+'.log')).read_text().strip()} for m in modules}
passed=r.returncode==0 and unchanged and dependency_unchanged and not unresolved and cache_fresh and all(v['empty'] for v in compile_logs.values()) and not(found-allowed) and 'error:' not in output and 'sorryAx' not in output
inputs={m:{'source_sha256':digest(base/(m+'.lean')),'olean_sha256':digest(base/(m+'.olean'))} for m in ['ActualInitialThetaWeightedArch','ActualInitialThetaWeightedArchLines','ActualInitialThetaWeightedInd1Common','ActualInitialThetaWeightedInd1Global']}
external_package={'TateCurvesTheta':{'source_sha256':digest(root/'.lake/packages/tate-curves-theta/TateCurvesTheta.lean'),'olean_sha256':digest(root/'.lake/packages/tate-curves-theta/.lake/build/lib/lean/TateCurvesTheta.olean')}}
refs={f:digest(root/'references'/f) for f in ['iut1.txt','iut3.txt','AbsTopIII.txt']}
result={'state':'pass' if passed else 'failed','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'FULL arch TM monoid automorphisms on ORIGINAL infinite completions; circle-cover sign rigidity; SAME finite/arch procession permutations and correlated original tensor-family action; proved source pi-ball component equality and least hull; actual source exterior lines and original all-place global determinant constructor application','declaration_count':len(names),'declarations':names,'axioms':sorted(found),'only_standard_axioms':not bool(found-allowed),'sources_oleans_unchanged':unchanged,'bindings':bindings,'compiled_caches_newer_than_sources':cache_fresh,'compile_logs':compile_logs,'toolchain':(root/'lean-toolchain').read_text().strip(),'mathlib_commit':'81a5d257c8e410db227a6665ed08f64fea08e997','project_import_graph':graph,'project_dependency_count':len(graph),'project_dependencies_unchanged':dependency_unchanged,'unresolved_project_imports':sorted(unresolved),'trusted_external_imports':sorted(trusted),'external_package_bindings':external_package,'reused_same_audit_log':'--reuse-audit-log' in sys.argv,'input_bindings':inputs,'reference_bindings':refs,'accepted_source_inputs':['ActualOriginalArchInd1.NativeReconstruction: exact pointed compact-circle universal-cover reconstruction of AbsTopIII Proposition5.8(iv)-(v), with actual Circle.exp square; no metric/region/determinant invariant as a field','ActualInitialThetaInd1Procession.NativeReconstruction: exact nonarch reconstruction on the original selected fields','NativeLogarithm / InitialThetaData / TwoTorsionRational / QPilotInputs'],'whole_U_proved':False,'all_log_Ind3_proved':False,'original_Theta_marking_proved':False,'corollary312_proved':False,'ABC_proved':False,'command':cmd,'exit_code':r.returncode,'log':str(log),'audit_sha256':digest(audit),'verifier_sha256':digest(Path(__file__))}
(base/'ActualOriginalArchInd1Verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['state','declaration_count','axioms','sources_oleans_unchanged','exit_code']}),flush=True)
sys.exit(0 if passed else 1)
