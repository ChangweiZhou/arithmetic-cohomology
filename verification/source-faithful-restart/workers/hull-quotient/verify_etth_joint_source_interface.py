#!/usr/bin/env python3
"""Single-module fresh export/audit of genuine arithmetic source-interface prerequisites."""
from pathlib import Path
from datetime import datetime,timezone
import os,json,re
import verify_arithmetic as v

module='ActualEtThJointSourceInterface'
source=v.HERE/(module+'.lean')
clean=v.uncomment(source.read_text())
if re.search(r'^\s*(?:axiom|opaque)\s|\b(?:sorry|admit)\b',clean,re.M):
 raise RuntimeError('Unproved declaration/placeholder in '+module)
names=v.declarations(source.read_text())
env=os.environ.copy()
env['LEAN_NUM_THREADS']='1'
env['LEAN_PATH']=':'.join(map(str,(v.HERE,v.HERE.parent/'descent-ipl',v.HERE.parent/'shifts-she',v.SCOPED)))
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
 'lean-toolchain','lake-manifest.json']
result={'scope':'Joint earlier EtTh STRUCTURAL INPUT SIGNATURE on SAME actual source groups: real core conjugation/nativeGK cyclotomic equivariance; actualell class/Npower and allN rigidity coherence; canonicalgraph property; original embedded normal/open/countable cover H; root/baseeta allN and cohomology ellroot relations. Conditional actual full connected/countable cover object and signed sections/commuting Ndiagrams constructed. Existence/canonical H/eta/geometric normalizedevaluation identity NOT proved or assumed as finalcomparison; no SHE/xi-f/simultaneousbound in input.',
 'verified_at':datetime.now(timezone.utc).isoformat(),'records':[r],'audited_declarations':count,
 'allowed_axioms':sorted(v.ALLOWED),'source_bindings':[{'path':p,'sha256':v.sha(v.PROJECT/p)} for p in bindings]}
(v.HERE/'etth-joint-source-interface-verification-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(f'PASS {count} genuine source-type declarations; standard axioms only',flush=True)
