#!/usr/bin/env python3
"""Single-module fresh export/audit of genuine arithmetic source-interface prerequisites."""
from pathlib import Path
from datetime import datetime,timezone
import os,json,re
import verify_arithmetic as v

module='ActualInitialThetaNativeValueProfile'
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
 'verification/source-faithful-restart/workers/hull-quotient/ActualInitialThetaGaussianPilot.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualInitialThetaSourcePacket.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualSourceInd2Family.lean',
 'verification/source-faithful-restart/workers/shifts-she/ActualOriginalThetaQEvaluationAnalytic.lean',
 'lean-toolchain','lake-manifest.json']
result={'scope':'Actual native mu_(2ell) branch choices by original positive Gaussian label and valuation-section place, before the existing full additive Ind2 action. A whole coefficient family satisfying actual twist equations is jointly realized. Trivial branches recover the historical root-only arithmetic subfamily. Each coefficient is a true signed reciprocal-ell theta SERIES value in the SAME holomorphic structure. No canonical eta evaluation witness, full original source-family identification, Theta-link, E1 upper bound, E2 one-sided epsilon lower approach, or commutation of Ind2 with field-unit multiplication is asserted.',
 'verified_at':datetime.now(timezone.utc).isoformat(),'records':[r],'audited_declarations':count,
 'allowed_axioms':sorted(v.ALLOWED),'source_bindings':[{'path':p,'sha256':v.sha(v.PROJECT/p)} for p in bindings]}
(v.HERE/'initial-theta-native-value-profile-verification-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(f'PASS {count} genuine source-type declarations; standard axioms only',flush=True)
