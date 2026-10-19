from pathlib import Path
from datetime import datetime,timezone
import subprocess,os,json,hashlib,time,sys
root=Path.cwd();own=root/'verification/source-faithful-restart/workers/shifts-she';manifest=json.loads((own/'ActualOriginalThetaConstantCoverRevalidationClosure.json').read_text());receipt=json.loads((own/'ActualOriginalThetaConstantCoverInstallReceipt.json').read_text());logs=own/'revalidation-logs';logs.mkdir(exist_ok=True);recordp=own/'ActualOriginalThetaConstantCoverRevalidationResult.json';resume='--resume' in sys.argv
record=json.loads(recordp.read_text())if resume and recordp.exists()else{'started_at':datetime.now(timezone.utc).isoformat(),'state':'running','steps':[],'scope':'New source transport +3 required primary +22 worker ancestor source-change revalidation only. No global build or global freshness claim.','source_install_receipt_sha256':hashlib.sha256((own/'ActualOriginalThetaConstantCoverInstallReceipt.json').read_bytes()).hexdigest()}
env=dict(os.environ,LEAN_NUM_THREADS='2',XDG_CACHE_HOME=str(root/'.cache-home'),LEAN_PATH=':'.join(map(str,[own,own.parent/'hull-quotient',own.parent/'descent-ipl',own.parent/'volume-comparison',own.parents[1]])))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save():
 q=recordp.with_suffix('.json.tmp');q.write_text(json.dumps(record,indent=2)+'\n');q.replace(recordp)
def status(phase,summary,remaining):
 p=own/'status.json';q=p.with_suffix('.json.tmp');q.write_text(json.dumps({'state':'running','phase':phase,'summary':summary,'remaining':remaining,'updated_at':datetime.now(timezone.utc).isoformat()},indent=2)+'\n');q.replace(p)
primarymods=['Iut.Anabelian.Genuine.QuotientTransport']+manifest['primary_affected_order']
assert sha(root/'Iut/Anabelian/Genuine/Theory.lean')==receipt['new_Theory_sha256']
assert sha(root/'Iut/Anabelian/Genuine/QuotientTransport.lean')==receipt['new_generic_sha256']
steps=[('primary-required-closure',['lake','build','Iut.Anabelian.GenuineEtale'],[root/Path(m.replace('.','/')).with_suffix('.lean')for m in primarymods],[root/'.lake/build/lib/lean'/Path(m.replace('.','/')).with_suffix('.olean')for m in primarymods])]
for item in manifest['ordered_sources']:
 if item['module'].startswith('Iut'):continue
 p=Path(item['path']);assert sha(p)==item['source_sha256'],item['module']
 args=['lake','env','lean','--root='+str(p.parent),'-DElab.async=false','-DrelaxedAutoImplicit=false','-Dwarn.sorry=true',str(p),'-o',str(p.with_suffix('.olean'))]
 if item['module']=='ActualThetaSectionExtension':args.insert(args.index(str(p)),'-DmaxHeartbeats=1000000')
 steps.append((item['module'],args,[p],[p.with_suffix('.olean')]))
for k,(name,args,inputs,outputs)in enumerate(steps):
 old=next((x for x in record['steps']if x['target']==name and x.get('exit_code')==0),None)
 if old and all(p.exists()and sha(p)==old['source_hashes'][str(p)]for p in inputs)and all(p.exists()and sha(p)==old['output_hashes'][str(p)]for p in outputs):
  print('CACHED '+name,flush=True);continue
 start=time.monotonic();at=datetime.now(timezone.utc).isoformat();log=logs/(name+'.log');status('Coherent revalidation '+str(k+1)+'/'+str(len(steps))+': '+name,'Source representation repair installed; prior source/artifacts preserved. Each compiler is sequential; all preceding affected dependencies are freshly checked.','Finish required26 module targets, then fresh public21 native audit and separate source declaration audit. No marking/3.12/global freshness claim.')
 print('START '+name+' '+at,flush=True)
 with log.open('w')as f:r=subprocess.run(args,env=env,cwd=root,stdout=f,stderr=subprocess.STDOUT)
 result={'target':name,'started_at':at,'finished_at':datetime.now(timezone.utc).isoformat(),'elapsed_seconds':round(time.monotonic()-start,3),'command':args,'exit_code':r.returncode,'source_hashes':{str(p):sha(p)for p in inputs},'output_hashes':{str(p):sha(p)for p in outputs if p.exists()},'log':str(log),'log_sha256':sha(log)}
 if name=='ActualThetaSectionExtension' and r.returncode==0:
  import re
  text=log.read_text();ms=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text)+[(n,'')for n in re.findall(r"'([^']+)' does not depend on any axioms",text)]
  provenance=json.loads((own.parent/'hull-quotient/theta-sections-quotient-verification-result.json').read_text());expected=set(next(x for x in provenance['records']if x['module']==name)['declarations'])
  used={n:sorted(a.strip()for a in aa.split(',')if a.strip())for n,aa in ms};assert len(ms)==len(expected) and set(used)==expected;assert all(set(a)<={'propext','Classical.choice','Quot.sound'}for a in used.values());result['fresh_emitted_section_axiom_audit']=used
 record.setdefault('attempts',[]).append(dict(result));record['steps']=[x for x in record['steps']if x['target']!=name]+[result];record['state']='running'if r.returncode==0 else'failed_target';save();print('DONE '+name+' exit='+str(r.returncode)+' seconds='+str(result['elapsed_seconds']),flush=True)
 if r.returncode:
  print(log.read_text()[-18000:],flush=True);sys.exit(r.returncode)
 if name in ['ActualOriginalThetaConstantCoverComparison','ActualOriginalThetaConstantCoverApplication']:
  (own/(name+'.log')).write_bytes(log.read_bytes())
record['state']='passed_required_closure';record['finished_at']=datetime.now(timezone.utc).isoformat();record['fresh_module_targets']=len(manifest['ordered_sources'])+1;save();status('Required26 source-change revalidation PASS; fresh audit next','New source quotient representation and exactly required affected ancestors compiled coherently. Old certificates remain old-source evidence. No unmodified unrelated rebuild.','Fresh public21 native application audit and new/changed source declarations; exact earlier pointed path witness still explicit.');print('PASS required26 affected module targets; coherent new-source closure',flush=True)
