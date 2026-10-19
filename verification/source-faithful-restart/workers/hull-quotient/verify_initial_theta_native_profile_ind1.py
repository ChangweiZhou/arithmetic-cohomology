#!/usr/bin/env python3
"""Single-module fresh export/audit of genuine arithmetic source-interface prerequisites."""
from pathlib import Path
from datetime import datetime,timezone
import os,json,re
import verify_arithmetic as v

module='ActualInitialThetaNativeProfileInd1'
source=v.HERE/(module+'.lean')
clean=v.uncomment(source.read_text())
if re.search(r'^\s*(?:axiom|opaque)\s|\b(?:sorry|admit)\b',clean,re.M):
 raise RuntimeError('Unproved declaration/placeholder in '+module)
names=v.declarations(source.read_text())
env=os.environ.copy()
env['LEAN_NUM_THREADS']='1'
env['LEAN_PATH']=':'.join(map(str,(v.HERE,v.HERE.parent/'descent-ipl',v.HERE.parent/'shifts-she',v.HERE.parent/'volume-comparison',v.SCOPED)))
env['XDG_CACHE_HOME']=str(v.PROJECT/'.cache-home')
r=v.run(module,env)
output=(v.HERE/(module+'.log')).read_text()
found=re.findall(r'depends on axioms:\s*\[([^]]*)\]',output,re.S)
bad=[a.strip() for ax in found for a in ax.split(',') if a.strip() not in v.ALLOWED]
if bad:raise RuntimeError('Unexpected axioms '+repr(bad))
count=len(re.findall(r'depends on axioms:|does not depend on any axioms',output))
if count!=len(names):raise RuntimeError(f'Audit count mismatch {count}!={len(names)}')
r.update({'declarations':names,'audited_declarations':count,'olean_sha256':v.sha(v.HERE/(module+'.olean'))})
bindings=['Iut/Concrete/LocalConstruct/Packet.lean',
 'Iut/Cor312/ThetaData/Basic.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualInitialThetaNativeProfileHull.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualInitialThetaInd1Procession.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualInitialThetaInd1Binding.lean',
 'verification/source-faithful-restart/workers/descent-ipl/ActualInitialThetaWeightedCorrelated.lean',
 'verification/source-faithful-restart/workers/descent-ipl/ActualInitialThetaWeightedInd1.lean',
 'Iut/Concrete/LocalConstruct/Hull.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualInitialThetaNativeValueProfile.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualGaussianInd2Hull.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualHullFrobenioidObject.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualInitialThetaGaussianPilot.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualInitialThetaSourcePacket.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualSourceInd2Family.lean',
 'verification/source-faithful-restart/workers/shifts-she/ActualOriginalThetaQEvaluationAnalytic.lean',
 'lean-toolchain','lake-manifest.json']
result={'scope':'The ENTIRE original categorical procession Ind1 acts on the SAME whole source-correlated native q-root/full mu_(2ell) profile times literal shell AFTER genuine additive Ind2. Actual roots by place, branches by(label,place), native Ind2 choices and all procession classes/lifts/permutations remain shared across tensor summands. Boundedness/openness and component admissibility/least hulls are derived, with exact earlier native reconstruction needed only for nonemptiness. Actual selected-zero relative determinant and faithful full Galois/cQ3 cover data are retained. No old smaller root-family bound is transferred, no unit/Ind2 commutation, no canonical eta witness, no whole Ind3/all-log identity, Theta-link or final E1/E2 comparison.',
 'verified_at':datetime.now(timezone.utc).isoformat(),'records':[r],'audited_declarations':count,
 'allowed_axioms':sorted(v.ALLOWED),'source_bindings':[{'path':p,'sha256':v.sha(v.PROJECT/p)} for p in bindings]}
(v.HERE/'initial-theta-native-profile-ind1-verification-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(f'PASS {count} genuine source-type declarations; standard axioms only',flush=True)
