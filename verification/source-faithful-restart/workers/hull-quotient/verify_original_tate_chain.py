#!/usr/bin/env python3
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess
import verify_arithmetic as v
HERE=v.HERE;PROJECT=v.PROJECT;VENDOR=HERE/'vendor/inversion-chain';ALLOWED=v.ALLOWED
state=json.loads((HERE/'inversion-chain-build-state.json').read_text())
assert state['state']=='completed'and state['completed']==59
for r in state['records']:
 s=VENDOR/Path(r['module'].replace('.','/')).with_suffix('.lean')
 assert v.sha(s)==r['source_sha256']
 assert v.sha(s.with_suffix('.olean'))==r['olean_sha256']
lean=subprocess.check_output(['lake','env','which','lean'],cwd=PROJECT,text=True).strip()
paths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=PROJECT,text=True).strip().split(':')
paths=[x for x in paths if '/.lake/packages/formal-schemes/'not in x]
env=os.environ.copy();env.update(LEAN_PATH=':'.join(map(str,[VENDOR,HERE,HERE.parent/'descent-ipl',HERE.parent/'shifts-she',v.SCOPED]))+':'+':'.join(paths),LEAN_NUM_THREADS='1',XDG_CACHE_HOME=str(PROJECT/'.cache-home'))
s=HERE/'ActualOriginalTateChain.lean';log=s.with_suffix('.log');o=s.with_suffix('.olean')
with log.open('w')as f:r=subprocess.run([lean,'--root='+str(HERE),'-DrelaxedAutoImplicit=false','-Dwarn.sorry=true',str(s),'-o',str(o)],cwd=PROJECT,env=env,stdout=f,stderr=subprocess.STDOUT)
out=log.read_text()
if r.returncode or 'declaration uses'in out or 'error:'in out:raise RuntimeError(out)
found=re.findall(r'depends on axioms:\s*\[([^]]*)\]',out,re.S)
bad=[a.strip()for ax in found for a in ax.split(',')if a.strip()not in ALLOWED]
if bad:raise RuntimeError('Unexpected axioms '+repr(bad))
count=len(re.findall(r'depends on axioms:|does not depend on any axioms',out));names=v.declarations(s.read_text());assert count==len(names)+2
result={'scope':'ORIGINAL actual selected completion integer ring, proved adic topology/completeness, unchanged corrected inversion-glued infinite formal Tate chain instantiated at both LITERAL q_X and prescribed2ell-root, exact root-power identity, true structural maps and integer-indexed open-chart cover. This is NOT identification with original formal LOG/tempered curve, canonical K_N/J_N normalized covers, source theta lines or Kummer class, whole Ind3 or target comparison. No period-q-squared model substitution.','verified_at':datetime.now(timezone.utc).isoformat(),'module':'ActualOriginalTateChain','returncode':0,'source_sha256':v.sha(s),'olean_sha256':v.sha(o),'audited_declarations':count,'declarations':['AlgebraicGeometry.tateChainInv','AlgebraicGeometry.tateChainInvStructMap']+names,'allowed_axioms':sorted(ALLOWED),'vendor_manifest_sha256':v.sha(HERE/'inversion-chain-vendor-manifest.json'),'vendor_build_state_sha256':v.sha(HERE/'inversion-chain-build-state.json'),'log':str(log.relative_to(PROJECT))}
(HERE/'original-tate-chain-verification-result.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS actual original adic Tate chains, source parameter identity and open cover; standard axioms only',flush=True)
