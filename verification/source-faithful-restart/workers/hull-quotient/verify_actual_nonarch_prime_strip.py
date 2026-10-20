#!/usr/bin/env python3
from pathlib import Path
from datetime import datetime,timezone
import os,json,re
import verify_arithmetic as v
name='ActualNonarchPrimeStrip';source=v.HERE/(name+'.lean');names=v.declarations(source.read_text())
env=os.environ.copy();env['LEAN_NUM_THREADS']='2';env['LEAN_PATH']=':'.join(map(str,(v.HERE,v.HERE.parent/'descent-ipl',v.HERE.parent/'shifts-she',v.SCOPED)));env['XDG_CACHE_HOME']=str(v.PROJECT/'.cache-home')
r=v.run(name,env);output=(v.HERE/(name+'.log')).read_text();found=re.findall(r'depends on axioms:\s*\[([^]]*)\]',output,re.S);bad=[a.strip() for ax in found for a in ax.split(',') if a.strip() not in v.ALLOWED]
if bad:raise RuntimeError('Unexpected axioms '+repr(bad))
count=len(re.findall(r'depends on axioms:|does not depend on any axioms',output))
if count!=len(names):raise RuntimeError('Audit count mismatch')
r.update({'scope':'Actual original D.V-completion connected Galois-cover categories at every finite Fmod place, source isomorph condition and FULL isomorphism groupoid of natural-iso classes of ALL equivalences; no field-aut restriction. Finite-place monoanalytic D-prime-strip only, before native-unit/Kummer reconstruction and arch TM integration.','verified_at':datetime.now(timezone.utc).isoformat(),'audited_declarations':count,'declarations':names,'allowed_axioms':sorted(v.ALLOWED),'source_bindings':[{'path':str(f.relative_to(v.PROJECT)),'sha256':v.sha(f)} for f in [v.HERE.parent/'shifts-she/ActualTautologicalLogFrobenioid.lean',v.SCOPED/'ActualLocalUnitSystem.lean',v.SCOPED/'ActualGaloisUnits.lean']]})
(v.HERE/'actual-nonarch-prime-strip-verification-result.json').write_text(json.dumps(r,indent=2)+'\n');print(f'PASS {count} actual finite-place prime-strip declarations; standard axioms only',flush=True)
