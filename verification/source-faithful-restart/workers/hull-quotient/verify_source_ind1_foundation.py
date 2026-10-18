#!/usr/bin/env python3
from pathlib import Path
from datetime import datetime,timezone
import os,json,re
import verify_arithmetic as v
env=os.environ.copy();env['LEAN_NUM_THREADS']='2';env['LEAN_PATH']=':'.join(map(str,(v.HERE,v.HERE.parent/'descent-ipl',v.HERE.parent/'shifts-she',v.SCOPED)));env['XDG_CACHE_HOME']=str(v.PROJECT/'.cache-home')
records=[];allnames=[]
for name in ['ActualOrbitTransport','ActualSemilinearNativeLogAction','ActualNonarchPrimeStripProcession']:
 source=v.HERE/(name+'.lean');names=v.declarations(source.read_text());r=v.run(name,env);output=(v.HERE/(name+'.log')).read_text();found=re.findall(r'depends on axioms:\s*\[([^]]*)\]',output,re.S);bad=[a.strip() for ax in found for a in ax.split(',') if a.strip() not in v.ALLOWED]
 if bad:raise RuntimeError('Unexpected axioms '+repr(bad))
 count=len(re.findall(r'depends on axioms:|does not depend on any axioms',output))
 if count!=len(names):raise RuntimeError('Audit count mismatch')
 r.update({'declarations':names,'audited_declarations':count});records.append(r);allnames+=names;print('PASS '+name,flush=True)
r={'scope':'Actual source finite-place D-prime-strip capsule-full procession retains ALL arithmetic natural-iso equivalence classes. All topological Galois-group isomorphisms give true connected-cover transport. Actual semilinear native unit-log maps transport full prequotient-H lattice markings and restrict to the actual ground field. Existence/action from each category equivalence still requires explicitly scoped genuine upstream reconstruction; not full Theta-family application.','verified_at':datetime.now(timezone.utc).isoformat(),'records':records,'audited_declarations':len(allnames),'declarations':allnames,'allowed_axioms':sorted(v.ALLOWED)}
(v.HERE/'source-ind1-foundation-verification-result.json').write_text(json.dumps(r,indent=2)+'\n');print(f'PASS {len(allnames)} original source Ind1 foundation declarations; standard axioms only',flush=True)
