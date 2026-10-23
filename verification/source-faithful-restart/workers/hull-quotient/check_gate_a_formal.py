"""Single-target Gate-A check in the isolated corrected formal-scheme context.

The actual 59-module vendor closure must already have matching successful
records. Other worker dependencies must exist in the ordinary checked output;
this runner never rebuilds that unrelated graph or uses old HERE oleans.
Only missing required external library artifacts are filled, under shared locks.
"""
from pathlib import Path
import sys,os,json,hashlib,subprocess,time
HERE=Path(__file__).resolve().parent
SFR=HERE.parents[1];ROOT=SFR.parents[1]
COMMON=SFR/'local-continuation-20261020';sys.path.insert(0,str(COMMON))
import check as c
VENDOR=HERE/'vendor/inversion-chain';OUT=HERE/'.gate-a-formal-build'
RECORD=HERE/'gate-a-formal-checks.json'
OWN={'GateARootChainAction','GateARootChainToChain','GateARootChainCuspCoeff','GateANodeCuspCoeff','GateARootChainActualTransition','GateARootChainGlue','GateANodeRootFormalOverlap','GateACuspRootFormalBasicOpen','GateACuspRootFormalChart','GateACuspRootSpec','GateACuspRootCoverEtale','GateACuspRootEtale','GateAOriginalCuspRootCover','GateACuspRootCoverGraded','GateACuspRootCoverSheaf','GateACuspRootCover','GateACuspRootSymmetry','GateANodeCuspRootShift','GateACuspRootAlgebra','GateANodeCuspRoot','GateACuspThetaPowerLine','GateAOriginalCuspThetaLimit','GateACuspThetaFullRestriction','GateACuspThetaLimit','GateANodeCuspTheta','GateACuspThetaSectionCompat','GateAOriginalCuspThetaSection','GateACuspLocalEquation','GateAOriginalDegreeOneLine','GateAOriginalDivisorCoefficient','GateAOriginalDivisorSection','GateAOriginalOverlapRestriction','GateAOriginalDivisorCompatibility','GateAFormalBackwardSectionConsumer','GateAEqualOpenSectionMaps','GateADirectOverlapRestriction','GateAFormalForwardSection','GateAFormalBackwardSections','GateAFormalSectionCoordinates','GateAOriginalNeighborMap','GateAOriginalForwardSection','GateACompositeSectionRestriction','GateAOpenImmersionComposition','GateANonadjacentNodes','GateANodePolynomialBackward','GateAOriginalPolynomialForward','GateANodePolynomialForward','GateAOpenSectionPullback','GateAFormalChartSections','GateAOriginalNodeRestriction','GateACompletionTransport','GateAFormalDivisorChartMaps','GateAFormalOverlapAdic','GateAFormalTripleIntersection','GateATripleStatementProbe','GateAFormalChartImageRelations','GateAChartImageProbe','GateAImportProbe','GateAFormalOverlapGeometry','GateAOpenImage','ActualOriginalTateChain','ActualQuadraticThetaDivisor','LocalSourceBindingFormalThetaDomain',
 'LocalSourceBindingFormalOverlapUnits','GateAThetaLine'}
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def main():
 if len(sys.argv)!=2 or sys.argv[1] not in OWN:raise SystemExit('Exactly one owned Gate-A formal target required')
 target=sys.argv[1]
 state=json.loads((HERE/'inversion-chain-build-state.json').read_text())
 assert state['state']=='completed' and state['completed']==59
 for r in state['records']:
  p=VENDOR/Path(r['module'].replace('.','/')).with_suffix('.lean')
  assert sha(p)==r['source_sha256'] and sha(p.with_suffix('.olean'))==r['olean_sha256']
 lean=subprocess.check_output(['lake','env','which','lean'],cwd=ROOT,text=True).strip()
 paths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=ROOT,text=True).strip().split(':')
 paths=[x for x in paths if '/.lake/packages/formal-schemes/' not in x]
 roots=[OUT,VENDOR,SFR/'.worker-build']+[Path(x) for x in paths]
 env=dict(os.environ,LEAN_PATH=':'.join(map(str,roots)),LEAN_NUM_THREADS='1')
 options=['-DrelaxedAutoImplicit=false','-DElab.async=false','-Dwarn.sorry=true','-DmaxErrors=12']
 context={'isolated_formal':True,'lean_sha256':sha(lean),'toolchain':sha(ROOT/'lean-toolchain'),
 'manifest':sha(ROOT/'lake-manifest.json'),'vendor_manifest':sha(HERE/'inversion-chain-vendor-manifest.json')}
 payload=json.loads(RECORD.read_text()) if RECORD.exists() else {'checks':[]}
 active=set();seen={}
 def save():
  temp=RECORD.with_suffix('.tmp');temp.write_text(json.dumps(payload,indent=2)+'\n');temp.replace(RECORD)
 def visit(m):
  if m in seen:return seen[m]
  if m in active:raise RuntimeError('Cycle '+m)
  rel=Path(*m.split('.')).with_suffix('.olean')
  if m in OWN:
   source=HERE/rel.with_suffix('.lean');output=OUT/rel;root=HERE
  else:
   for out in roots[1:]:
    output=out/rel
    if output.exists():seen[m]=output;return output
   if '.' not in m:raise RuntimeError('Missing ordinary worker artifact; check it with main checker first: '+m)
   for out in roots[3:]:
    root=Path(str(out).split('/.lake/build/lib/lean')[0]) if '/.lake/build/lib/lean' in str(out) else out
    source=root/rel.with_suffix('.lean')
    if source.exists():output=out/rel;break
   else:raise RuntimeError('Missing external import '+m)
  module_options=options+(['-s','262144','-DElab.async=false','-j1'] if m in {'LocalSourceBindingFormalOverlapUnits','GateAThetaLine'} else [])
  active.add(m)
  deps={n:sha(visit(n)) for n in c.imports(source)}
  with c.artifact_lock(output) as lock:
   if m not in OWN and output.exists():seen[m]=output;active.remove(m);return output
   key=hashlib.sha256(json.dumps({'source':sha(source),'dependencies':deps,'context':context,'options':module_options},sort_keys=True).encode()).hexdigest()
   log=HERE/'gate-a-formal-logs'/(m+'.log')
   prior=next((r for r in reversed(payload['checks']) if r['module']==m),None)
   if prior and prior['accepted'] and prior['key']==key and output.exists() and prior['olean_sha256']==sha(output) and log.exists() and prior['log_sha256']==sha(log) and not c.log_problems(log.read_text()):
    print('Reuse checked '+m,flush=True);seen[m]=output;active.remove(m);return output
   log.parent.mkdir(parents=True,exist_ok=True);output.parent.mkdir(parents=True,exist_ok=True)
   c.progress_event('checking','Gate A formal domain: '+m)
   print('CHECK '+m,flush=True);start=time.monotonic()
   command=[lean,'--root='+str(root),*module_options,str(source),'-o',str(output)]
   with log.open('w') as f:result=subprocess.run(command,cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT,pass_fds=(lock.fileno(),))
   text=log.read_text();accepted=result.returncode==0 and output.exists() and not c.log_problems(text)
   r={'module':m,'source':str(source.relative_to(ROOT)),'source_sha256':sha(source),'key':key,'context':context,'options':module_options,'exit_code':result.returncode,'seconds':round(time.monotonic()-start,2),'accepted':accepted,'log_path':str(log.relative_to(ROOT)),'log_sha256':sha(log),'finished_at':c.now(),'command':command}
   if accepted:r['olean_sha256']=sha(output)
   payload['checks'].append(r);save()
   if not accepted:output.unlink(missing_ok=True);print(text[-15000:],flush=True);raise RuntimeError('Failed '+m)
   print('PASS '+m+' '+str(r['seconds'])+'s',flush=True);seen[m]=output;active.remove(m);return output
 with c.artifact_lock(RECORD,blocking=False):
  try:visit(target)
  except BaseException:c.progress_event('waiting','Gate A check stopped; repair in progress');raise
  c.progress_event('working','Gate A formal target passed: '+target)
if __name__=='__main__':main()
