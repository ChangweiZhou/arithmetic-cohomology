#!/usr/bin/env python3
"""Scoped audit of genuine CAF arithmetic, determinant metric, all-place assembly.

Does not build Iut or rerun previous audits. Reuses each fresh separately
compiled owned module by default, then runs a fresh unique combined audit.
"""
from datetime import datetime, timezone
import hashlib,json,os,re,subprocess,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
RESTART=HERE.parents[1]
ROOT=HERE.parents[3]
SEARCH=[HERE,RESTART/'workers/shifts-she',RESTART/'workers/descent-ipl',
        RESTART/'workers/hull-quotient',RESTART]
env=os.environ.copy()
env.update(LEAN_NUM_THREADS='2',LEAN_PATH=':'.join(map(str,SEARCH)),
           XDG_CACHE_HOME=str(ROOT/'.cache-home'))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
modules=['ActualArchimedeanCAF','ActualArchDeterminantMetric',
         'ActualArchGlobalLocalization','ActualArchIntegrationAudit']
records=[]
for m in modules:
    source=HERE/(m+'.lean'); compiled=source.with_suffix('.olean')
    reuse=(m!='ActualArchIntegrationAudit' and '--fresh' not in sys.argv[1:]
           and compiled.exists() and compiled.stat().st_mtime>=source.stat().st_mtime)
    command=['lake','env','lean',f'--root={HERE}','-DrelaxedAutoImplicit=false',
             '-Dwarn.sorry=true',str(source)]
    if m!='ActualArchIntegrationAudit':command+=['-o',str(compiled)]
    if not reuse:
        with (HERE/(m+'.log')).open('w') as log:
            run=subprocess.run(command,cwd=ROOT,env=env,stdout=log,stderr=subprocess.STDOUT)
        assert run.returncode==0, f'{m} failed; inspect {m}.log'
    rec={'module':m,'command':command,'exit_code':0,
         'source_sha256':sha(source),'reused_scoped_compilation':reuse}
    if compiled.exists():rec['olean_sha256']=sha(compiled)
    records.append(rec)
audit=(HERE/'ActualArchIntegrationAudit.log').read_text()
rows=re.findall(r'depends on axioms:\s*\[([^]]*)\]',audit,re.S)
axioms={a.strip() for row in rows for a in row.split(',') if a.strip()}
expected=(HERE/'ActualArchIntegrationAudit.lean').read_text().count('#print axioms')
count=len(rows)+len(re.findall('does not depend on any axioms',audit))
assert count==expected,(count,expected)
assert axioms<={'propext','Classical.choice','Quot.sound'},axioms
bindings={}
for mod in ['ActualNonarchGlobalCollection','ActualGlobalRealified',
            'ActualGaloisMuFrobenioid','ActualArchimedeanUnits',
            'SourceFrobenioidFormalQuotient','SourceFrobenioidModelFrobenioid',
            'ActualNativeLocalization']:
    src=next(p/(mod+'.lean') for p in SEARCH if (p/(mod+'.lean')).exists())
    obj=src.with_suffix('.olean')
    assert obj.exists() and obj.stat().st_mtime>=src.stat().st_mtime,mod
    bindings[mod]={'source_path':str(src),'source_sha256':sha(src),'olean_sha256':sha(obj)}
result={'completed_at':datetime.now(timezone.utc).isoformat(),
        'scope':'Actual complex CAF arithmetic/own mu/Kummer covering/log-shell/signs; true top exterior determinant metric and Haar factor; prescribed nonzero arch all-place arithmetic collection. Not full source D_v/cuspidal CAF reconstruction or original Theta/log family.',
        'full_corollary312_proof':False,'records':records,
        'audited_declarations':count,'axioms':sorted(axioms),
        'input_kernel_bindings':bindings,
        'lean_toolchain':(ROOT/'lean-toolchain').read_text().strip(),
        'mathlib_commit':subprocess.check_output(['git','rev-parse','HEAD'],
            cwd=ROOT/'.lake/packages/mathlib',text=True).strip(),
        'source_binding':['IUTI Example3.4(i)-(ii), Remark3.4.2, pp80-82; Example3.5(i), p84',
                          'IUTIII Proposition1.2(v),(vii), pp30-33; Remark1.2.2(ii), p36',
                          'IUTIII Remark3.9.5(vii),(ix), pp130-144; Theorem3.11(ii)(a), Ind3 pp155-156',
                          'AbsTopIII Definition2.1, pp50-52; Definition4.1(i), p101; Proposition5.8(iv)-(vi), pp140-141'],
        'full_lake_build':False}
(HERE/'arch-integration-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'exit_code':0,'audited_declarations':count,'axioms':sorted(axioms),
                  'full_corollary312_proof':False,'full_lake_build':False},indent=2))
