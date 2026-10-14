#!/usr/bin/env python3
"""Reproduce the attachment and audit the new formalization only."""
from pathlib import Path
import datetime,hashlib,json,re,shutil,subprocess,sys,tempfile,time
ROOT=Path(__file__).resolve().parents[1]
PREFIX='RequestProject/Parshin/MWDivisionFrobenius'
DOC=ROOT/'docs/Parshin'
SOURCE=DOC/'sources/mw_division_frobenius_20261014/attachment'
CORE=['FiniteDivision','Amplification','SublinearBounds','FiniteBridge','CoefficientDiagnostic',
      'FrobeniusField','ParameterArithmetic','StreamLoss','RationalFiniteness','Application','DyadicDiagnostic']
PRIMES=[11,19,23,31,43,47,59,67,71,79,83,103,107]
runs,logs=[],[]
previous_path=DOC/'MW_DIVISION_FROBENIUS_20261014.verification.json'
previous=json.loads(previous_path.read_text()) if '--reuse-verified' in sys.argv and previous_path.exists() else None
cache={run['source']:run for run in previous['runs']} if previous else {}
if previous:
    for relative,run in cache.items():
        if relative in [PREFIX+'.lean',PREFIX+'/KernelAudit.lean']:continue
        assert run['exit_code']==0 and hashlib.sha256((ROOT/relative).read_bytes()).hexdigest()==run['source_sha256'], 'changed cached source'
manifest=json.loads((SOURCE/'MANIFEST.json').read_text())
for path,sha in manifest.items():assert hashlib.sha256((SOURCE/path).read_bytes()).hexdigest()==sha,path
with tempfile.TemporaryDirectory(prefix='mw-division-frobenius-reproduction-') as td:
    scratch=Path(td)/'attachment';shutil.copytree(SOURCE,scratch)
    for script,output in [('check_coefficients.py','coefficient_results.json'),('check_frobenius.py','frobenius_results.json')]:
        result=subprocess.run([sys.executable,str(scratch/script)],cwd=scratch,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        assert result.returncode==0,result.stdout
        assert (scratch/output).read_bytes()==(SOURCE/output).read_bytes(),output
        logs.append(script+'\n'+result.stdout)
before={p:p.read_bytes() for p in (ROOT/PREFIX/'Primes').glob('*.lean')}
before[ROOT/PREFIX/'DyadicRows.lean']=(ROOT/PREFIX/'DyadicRows.lean').read_bytes()
generator=subprocess.run([sys.executable,'scripts/generate_mw_frobenius_rows.py'],cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
assert generator.returncode==0,generator.stdout
dyadic_generator=subprocess.run([sys.executable,'scripts/generate_mw_dyadic_rows.py'],cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
assert dyadic_generator.returncode==0,dyadic_generator.stdout
assert all(path.read_bytes()==data for path,data in before.items()),'generator changed formal source'
logs.append('source generator\n'+generator.stdout)
paths=[ROOT/PREFIX/(n+'.lean') for n in CORE]+[ROOT/PREFIX/'Primes'/f'P{p}.lean' for p in PRIMES]
paths += [ROOT/PREFIX/'DyadicRows.lean']
paths += [ROOT/(PREFIX+'.lean'),ROOT/PREFIX/'KernelAudit.lean']
for path in paths:
    relative=path.relative_to(ROOT).as_posix();cmd=['lake','env','lean','-j1']
    if path.name!='KernelAudit.lean':
        artifact=Path('.lake/build/lib/lean')/Path(relative).with_suffix('.olean')
        (ROOT/artifact).parent.mkdir(parents=True,exist_ok=True)
        cmd+=['-o',str(artifact)]
    cmd+=[relative];start=time.monotonic()
    sha=hashlib.sha256(path.read_bytes()).hexdigest()
    if relative in cache and cache[relative]['source_sha256']==sha and path.name!='KernelAudit.lean' and (ROOT/artifact).exists():
        run=dict(cache[relative]);run['reused_from_verified_utc']=previous['verified_utc']
        runs.append(run);logs.append(relative+'\nReused successful focused compilation with matching source hash from '+previous['verified_utc'])
        print(relative,'0 (verified cache)',flush=True)
        continue
    result=subprocess.run(cmd,cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    logs.append(relative+'\n'+result.stdout)
    runs.append({'source':relative,'command':cmd,'exit_code':result.returncode,'seconds':round(time.monotonic()-start,3),
                 'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest()})
    print(relative,result.returncode,flush=True)
    if result.returncode:print(result.stdout,flush=True);raise SystemExit(result.returncode)
audit=logs[-1];assert 'MW_DIVISION_FROBENIUS_KERNEL_PASSED' in audit
count=lambda paths:sum(len(re.findall(r'^theorem ',p.read_text(),re.M)) for p in paths)
general=count([ROOT/PREFIX/(n+'.lean') for n in CORE]);rowcount=count([ROOT/PREFIX/'Primes'/f'P{p}.lean' for p in PRIMES]+[ROOT/PREFIX/'DyadicRows.lean'])
finite=json.loads((SOURCE/'frobenius_results.json').read_text())
coeff=json.loads((SOURCE/'coefficient_results.json').read_text())
receipt={'scope':'eleven general modules, thirteen prime modules, dyadic row module, umbrella and kernel audit; no full repository build',
         'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
         'previous_head':'5363f202ecd89d80c015873873e1658f9ce5d504','runs':runs,
         'general_named_theorems':general,'prime_row_named_certificates':rowcount,'named_theorems':general+rowcount,
         'kernel_audit':audit,'manifest_hashes_verified':len(manifest),'generator_byte_identical':True,
         'attachment_outputs_byte_identical':True,'finite_specializations':finite['specializations'],
         'finite_primes':finite['distinct_primes'],'attachment_exact_assertions':finite['exact_assertions'],
         'coefficient_controls':len(coeff['checks']),'combined_odd_modulus':finite['combined_odd_modulus'],
         'independent_plane_censuses_in_lean':4,'lean_toolchain':(ROOT/'lean-toolchain').read_text().strip(),
         'reused_compile_entries':sum('reused_from_verified_utc' in r for r in runs),
         'previous_focused_kernel_audit':previous['kernel_audit'] if previous else None,
         'formal_boundary':[
             'Finite generation really produces Gamma/m Gamma and finite representatives; no division operation leaving Gamma is assumed.',
             'Division amplification consumes classical rootwise Roth/Ridout bounds, etale inverse-branch comparison and canonical-height laws; those geometric and Diophantine inputs are explicit, not new Lean proofs of Roth or Mordell-Weil.',
             'All-chamber parameter arithmetic, little-o conversion, fixed-family error domination, strict stream-loss deduction, elementary rational Northcott and conditional finite-fibre finiteness are Lean proved.',
             'The actual proper stable families, their local Weil metrics, delta asymptotics, isogeny comparison and analytic target lower bound remain geometric/analytic inputs.',
             'All 38 signed finite identities and exact orders use Mathlib actual elliptic groups. Four complete plane censuses are independently kernel checked; all listed plane equations and their quotient image lists are checked in every row.',
             'The reported Cartier/RM matrix arithmetic is kernel checked; actual Cartier coefficient extraction, Fp and Fp^2 counts, ordinarity and irreducibility computations are reproduced by the source checker, not newly identified with actual Prym cohomology or endomorphisms in Lean.',
             'The actual Ceresa/Poincare specialization identity and c=2 remain unproved. The row theorems give conditional integral/dyadic congruences, and Lean proves arbitrarily large alternatives satisfy the combined modulus.',
             'No effective height cutoff, finite-row rejection, new global stress row, canonical regulator value or BMY theorem is claimed.']}
(DOC/'MW_DIVISION_FROBENIUS_20261014.verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
(DOC/'MW_DIVISION_FROBENIUS_20261014.focused-check.txt').write_text('\n'.join(logs))
print(json.dumps({'compile_audit_steps':len(runs),'general_theorems':general,'row_certificates':rowcount,
                  'named_theorems':general+rowcount,'finite_assertions':finite['exact_assertions'],'kernel':'PASS'}),flush=True)
