#!/usr/bin/env python3
"""Fresh export/audit of only the new actual theta extension and original base quotient."""
from datetime import datetime,timezone
import os,json,re
import verify_arithmetic as v

MODULES=['ActualThetaSectionExtension','ActualThetaGeometricQuotient']
env=os.environ.copy();env['LEAN_NUM_THREADS']='1'
env['LEAN_PATH']=':'.join(map(str,(v.HERE,v.HERE.parent/'descent-ipl',v.HERE.parent/'shifts-she',v.SCOPED)))
env['XDG_CACHE_HOME']=str(v.PROJECT/'.cache-home')
records=[];allnames=[]
for module in MODULES:
 source=v.HERE/(module+'.lean');clean=v.uncomment(source.read_text())
 if re.search(r'^\s*(?:axiom|opaque)\s|\b(?:sorry|admit)\b',clean,re.M):
  raise RuntimeError('Unproved declaration/placeholder in '+module)
 names=v.declarations(source.read_text());r=v.run(module,env)
 output=(v.HERE/(module+'.log')).read_text()
 found=re.findall(r'depends on axioms:\s*\[([^]]*)\]',output,re.S)
 bad=[a.strip() for ax in found for a in ax.split(',') if a.strip() not in v.ALLOWED]
 if bad:raise RuntimeError('Unexpected axioms '+repr(bad))
 count=len(re.findall(r'depends on axioms:|does not depend on any axioms',output))
 if count!=len(names):raise RuntimeError(f'Audit count mismatch {count}!={len(names)}')
 r.update({'declarations':names,'audited_declarations':count,'olean_sha256':v.sha(v.HERE/(module+'.olean'))})
 records.append(r);allnames+=names;print('PASS '+module,flush=True)
result={'scope':'Actual true cyclotomic semidirect extension muN semidirect original PiY; actual continuous algebraic/cocycle sections, exact coefficient coboundary conjugacy, real subgroup half-denominator restriction/section pair. Actual once-punctured E base and localized original underlined cover, compatible arithmetic restriction input, true closed third-commutator theta quotient, original underlined geometric image and actual native cyclotomic intersection (no silently canceled ell-index). Source-shaped geometric restriction input type. NOT existence of original canonical eta, its all-N unit-Kummer orbit/rigidification, full Out/environment reconstruction, normalized IUTII mu-minus evaluation binding, whole Ind3 or Cor3.12.',
 'verified_at':datetime.now(timezone.utc).isoformat(),'records':records,'audited_declarations':len(allnames),
 'allowed_axioms':sorted(v.ALLOWED),'unchanged_source_types_sha256':v.sha(v.HERE/'ActualThetaKummerSourceTypes.lean')}
(v.HERE/'theta-sections-quotient-verification-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(f'PASS {len(allnames)} actual source extension/quotient declarations; standard axioms only',flush=True)
