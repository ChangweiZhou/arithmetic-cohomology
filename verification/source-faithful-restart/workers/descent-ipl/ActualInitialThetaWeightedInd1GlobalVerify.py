import pathlib,re,json,hashlib,subprocess,os,datetime,sys
root=pathlib.Path.cwd(); out=root/'verification/source-faithful-restart/workers/descent-ipl'
modules={m:'Iut.SourceFaithful.'+m for m in ['ActualInitialThetaWeightedInd1Common','ActualInitialThetaWeightedInd1Global']}
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
bindings={m:{'source_sha256':digest(out/(m+'.lean')),'olean_sha256':digest(out/(m+'.olean'))} for m in modules}
pattern=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|local)\s+)?(?:def|abbrev|theorem|lemma|instance)\s+([^\s(:\n]+)',re.M)
names=[]
for m,ns in modules.items():
 for n in pattern.findall((out/(m+'.lean')).read_text()):
  if n!=':': names.append(ns+'.'+n)
audit=out/'ActualInitialThetaWeightedInd1GlobalAudit.lean'
audit.write_text('\n'.join('import '+m for m in modules)+'\n\n'+'\n'.join('#print axioms '+n for n in names)+'\n')
env=os.environ.copy();env['LEAN_NUM_THREADS']='1';env['XDG_CACHE_HOME']=str(root/'.cache-home');env['LEAN_PATH']=':'.join(str(root/'verification/source-faithful-restart'/p) for p in ['workers/descent-ipl','workers/volume-comparison','workers/shifts-she','workers/hull-quotient',''])
cmd=['lake','env','lean','--root='+str(out),'-DrelaxedAutoImplicit=false','-Dwarn.sorry=true',str(audit)]
log=out/'ActualInitialThetaWeightedInd1GlobalAudit.log'
with log.open('w') as f:r=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,env=env)
text=log.read_text(); allowed={'propext','Classical.choice','Quot.sound'};found=set()
for block in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',text,re.S): found.update(x.strip() for x in block.split(',') if x.strip())
unchanged=all(bindings[m]['source_sha256']==digest(out/(m+'.lean')) and bindings[m]['olean_sha256']==digest(out/(m+'.olean')) for m in modules)
passed=r.returncode==0 and unchanged and not(found-allowed) and 'error:' not in text and 'sorryAx' not in text
input_modules=['ActualInitialThetaWeightedDeterminant','ActualInitialThetaWeightedPower','ActualInitialThetaWeightedLocal','ActualInitialThetaWeightedSupport','ActualInitialThetaWeightedGoodHull','ActualInitialThetaWeightedIntegralNorm','ActualInitialThetaWeightedCofinite','ActualInitialThetaWeightedArch','ActualInitialThetaWeightedArchLines','ActualInitialThetaWeightedCorrelated','ActualInitialThetaWeightedInd1','ActualInitialThetaWeightedInd1Determinant','ActualInitialThetaWeightedInd1Local']
inputs={m:{'source_sha256':digest(out/(m+'.lean')),'olean_sha256':digest(out/(m+'.olean'))} for m in input_modules}
external_paths={m:root/'verification/source-faithful-restart/workers/shifts-she' for m in ['ActualOriginalInd1GoodSupport','ActualSourceCommonNormalization','ActualSourceCommonRootNormalization']}
external={m:{'source_sha256':digest(folder/(m+'.lean')),'olean_sha256':digest(folder/(m+'.olean'))} for m,folder in external_paths.items()}
result={'state':'pass' if passed else 'failed','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'DIRECT source-correlated full NONARCH categorical-Ind1 hull/weighted determinant/common-processionM all-place arithmetic application, derived finite support and literal actual arch exterior-line tensor powers; native sections before mu. No full arch procession/all-log-Ind3/whole U/original Theta-link interpretation/fixed-q comparison claim','declaration_count':len(names),'declarations':names,'axioms':sorted(found),'only_standard_axioms':not bool(found-allowed),'sources_oleans_unchanged':unchanged,'bindings':bindings,'input_bindings':inputs,'external_input_bindings':external,'accepted_source_inputs':['NativeLogarithm','ActualInitialThetaInd1Procession.NativeReconstruction (exact category/Galois/native unit-lattice reconstruction, no comparison)','InitialThetaData/TwoTorsionRational/QPilotInputs'],'whole_U_proved':False,'corollary312_proved':False,'ABC_proved':False,'command':cmd,'exit_code':r.returncode,'log':str(log),'audit_sha256':digest(audit)}
(out/'ActualInitialThetaWeightedInd1GlobalVerification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['state','declaration_count','axioms','sources_oleans_unchanged','exit_code']}),flush=True)
sys.exit(0 if passed else 1)
