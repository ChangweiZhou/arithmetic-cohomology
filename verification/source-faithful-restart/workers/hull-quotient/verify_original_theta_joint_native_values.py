#!/usr/bin/env python3
"""Single-module fresh export/audit of genuine arithmetic source-interface prerequisites."""
from pathlib import Path
from datetime import datetime,timezone
import os,json,re
import verify_arithmetic as v

module='ActualOriginalThetaJointNativeValues'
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
bindings=['Iut/Anabelian/Genuine/Pi1.lean','Iut/Anabelian/Tempered.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualHolomorphicPrimeStrip.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualNonarchPrimeStrip.lean',
 'verification/source-faithful-restart/workers/descent-ipl/ActualLocalFieldRealization.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualEtThJointSourceInterface.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualThetaRelativeRestriction.lean',
 'verification/source-faithful-restart/workers/shifts-she/ActualOriginalThetaResidueLocal.lean',
 'verification/source-faithful-restart/workers/shifts-she/ActualOriginalThetaResidueFibres.lean',
 'verification/source-faithful-restart/workers/shifts-she/ActualOriginalThetaResiduePaths.lean',
 'verification/source-faithful-restart/workers/shifts-she/ActualOriginalThetaQEvaluationAnalytic.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualThetaNativeEvaluationBinding.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualInitialThetaNativeValueProfile.lean',
 'lean-toolchain','lake-manifest.json']
result={'scope':'Bounded joint all-label APPLICATION of exact earlier EtTh/IUTII native input on ONE actual original H/root-eta environment/q-root/tau/zero-label residue-path-lift. Produces one actual full mu_(2ell) branch family across ALL original positive Gaussian labels, retaining the SAME allN native Kummer values and every actual point/path/H-lift label. The canonical earlier joint witness/source identification itself is not supplied or constructed. This is within the SAME holomorphic structure, not a horizontal Theta-link, whole Ind3/all-log identity, E1 upper bound or E2 one-sided epsilon lower approach.',
 'verified_at':datetime.now(timezone.utc).isoformat(),'records':[r],'audited_declarations':count,
 'allowed_axioms':sorted(v.ALLOWED),'source_bindings':[{'path':p,'sha256':v.sha(v.PROJECT/p)} for p in bindings]}
(v.HERE/'original-theta-joint-native-values-verification-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(f'PASS {count} genuine source-type declarations; standard axioms only',flush=True)
