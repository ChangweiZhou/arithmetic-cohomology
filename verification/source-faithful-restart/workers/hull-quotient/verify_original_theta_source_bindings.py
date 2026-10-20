#!/usr/bin/env python3
"""Fresh scoped export/audit of two ordinary original source bindings only."""
from pathlib import Path
from datetime import datetime,timezone
import os,json,re
import verify_arithmetic as v
modules=['ActualOriginalThetaSourceConstants','ActualOriginalThetaSourceArithmetic']
env=os.environ.copy()
env['LEAN_NUM_THREADS']='1'
env['LEAN_PATH']=':'.join(map(str,(v.HERE,v.HERE.parent/'descent-ipl',v.HERE.parent/'shifts-she',v.HERE.parent/'volume-comparison',v.SCOPED)))
env['XDG_CACHE_HOME']=str(v.PROJECT/'.cache-home')
records=[]
for module in modules:
 source=v.HERE/(module+'.lean')
 clean=v.uncomment(source.read_text())
 if re.search(r'^\s*(?:axiom|opaque)\s|\b(?:sorry|admit)\b',clean,re.M):
  raise RuntimeError('Unproved declaration/placeholder in '+module)
 names=v.declarations(source.read_text())
 r=v.run(module,env)
 output=(v.HERE/(module+'.log')).read_text()
 found=re.findall(r'depends on axioms:\s*\[([^]]*)\]',output,re.S)
 bad=[a.strip() for ax in found for a in ax.split(',') if a.strip() not in v.ALLOWED]
 if bad:raise RuntimeError('Unexpected axioms '+repr(bad))
 count=len(re.findall(r'depends on axioms:|does not depend on any axioms',output))
 if count!=len(names):raise RuntimeError(f'Audit count mismatch {count}!={len(names)}')
 r.update({'declarations':names,'audited_declarations':count,'olean_sha256':v.sha(v.HERE/(module+'.olean'))})
 records.append(r)
 print(f'PASS {module} {count}',flush=True)
bindings=['references/EtTh.txt','references/iut2.txt',
 'verification/source-faithful-restart/workers/hull-quotient/ActualThetaKummerSourceTypes.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualNonarchPrimeStrip.lean',
 'verification/source-faithful-restart/workers/hull-quotient/ActualThetaNativeEvaluationBinding.lean',
 'verification/source-faithful-restart/workers/descent-ipl/ActualLocalFieldRealization.lean',
 'verification/source-faithful-restart/workers/shifts-she/ActualOriginalThetaQEvaluationPoints.lean',
 'verification/source-faithful-restart/workers/shifts-she/ActualOriginalThetaResidueLocal.lean',
 'verification/source-faithful-restart/workers/shifts-she/ActualOriginalThetaResidueFibres.lean',
 'verification/source-faithful-restart/workers/shifts-she/ActualOriginalThetaResiduePaths.lean',
 'lean-toolchain','lake-manifest.json']
result={'scope':'Ordinary SAME-original-source identifications only: actual original q half and ALL ambient square-root choices yield literal native K2=K, with same Tate parameter; exact true prequotient constant-action equation derives the actual path arithmetic square and conversely. The constant-action equation/marked path existence/canonical H-eta identity itself are NOT supplied. No generic wrapper, Theta-link, SHE, all-log or E1/E2 input.',
 'verified_at':datetime.now(timezone.utc).isoformat(),'records':records,
 'audited_declarations':sum(r['audited_declarations'] for r in records),
 'allowed_axioms':sorted(v.ALLOWED),
 'source_bindings':[{'path':p,'sha256':v.sha(v.PROJECT/p)} for p in bindings]}
f=v.HERE/'original-theta-source-bindings-verification-result.json';t=f.with_suffix('.json.tmp');t.write_text(json.dumps(result,indent=2)+'\n');t.replace(f)
print(f'PASS {result["audited_declarations"]} genuine ordinary source bindings; standard axioms only',flush=True)
