#!/usr/bin/env python3
"""Kernel/axiom audit of new actual local cQ3 and source-weight integration only."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,os,re,subprocess,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_arithmetic as shared
HERE=shared.HERE
MODULES=('ActualHullFrobenioidObject','ActualWeightedNativeDeterminant','ActualSourceDeterminantWeights')

def main():
    env=os.environ.copy();env['LEAN_NUM_THREADS']='2'
    env['LEAN_PATH']=':'.join(map(str,(HERE,HERE.parent/'descent-ipl',shared.SCOPED)))
    env['XDG_CACHE_HOME']=str(shared.PROJECT/'.cache-home')
    names=[];records=[]
    for module in MODULES:
        source=HERE/(module+'.lean')
        clean=shared.uncomment(source.read_text())
        if re.search(r'^\s*(?:axiom|opaque)\s|\b(?:sorry|admit)\b',clean,re.M):
            raise RuntimeError('Unproved declaration in '+module)
        cache=HERE/(module+'.olean')
        if not cache.exists():raise RuntimeError('Missing cache '+module)
        if source.stat().st_mtime_ns>cache.stat().st_mtime_ns:
            raise RuntimeError('Cache predates source '+module)
        log=(HERE/(module+'.log')).read_text()
        if 'error:' in log or 'declaration uses' in log:
            raise RuntimeError('Compile diagnostic '+module)
        records.append({'module':module,'source_sha256':shared.sha(source),
          'log':str((HERE/(module+'.log')).relative_to(shared.PROJECT))})
        names.extend(shared.declarations(source.read_text()))
    (HERE/'IntegrationCombinedAudit.lean').write_text('\n'.join('import '+m for m in MODULES)+'\n\n'+
        '\n'.join('#print axioms '+n for n in names)+'\n')
    audit=shared.run('IntegrationCombinedAudit',env,audit=True)
    output=(HERE/'IntegrationCombinedAudit.log').read_text()
    axioms=re.findall(r'depends on axioms:\s*\[([^]]*)\]',output,re.S)
    bad=[x.strip() for xs in axioms for x in xs.split(',') if x.strip() not in shared.ALLOWED]
    if bad:raise RuntimeError('Unexpected axioms '+repr(bad))
    count=len(re.findall(r'depends on axioms:|does not depend on any axioms',output))
    if count!=len(names):raise RuntimeError('Audit count mismatch')
    deps=[HERE/'ActualSelectedFactorStructure.lean',HERE/'SourceFrobenioidStructurePoly.lean',
      HERE.parent/'descent-ipl/ActualLocalFieldRealization.lean',
      HERE.parent/'descent-ipl/ActualCompletionTower.lean',
      HERE.parent/'descent-ipl/ActualPAdicGaloisFrobenioid.lean']
    data={'scope':'Genuine unweighted local hull Frobenioid Bv and full Galois-cover cQ3 functor; actual shared-selected-field weighted normalized determinant lines and M; exact source N_v and exponent products on actual chosen completion extensions. No whole marked global collection, common root/twist assembly, archimedean output, or Cor3.12 claim.',
      'verified_at':datetime.now(timezone.utc).isoformat(),'records':records,'audit':audit,
      'audited_declarations':count,'declarations':names,'allowed_axioms':sorted(shared.ALLOWED),
      'source_bindings':[{'path':str(p.relative_to(shared.PROJECT)),'sha256':shared.sha(p)} for p in deps]}
    (HERE/'integration-verification-result.json').write_text(json.dumps(data,indent=2)+'\n')
    print(f'PASS {count} new integration declarations; standard axioms only',flush=True)
if __name__=='__main__':main()
