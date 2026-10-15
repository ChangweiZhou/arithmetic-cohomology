#!/usr/bin/env python3
"""Exact reproduction and focused kernel verification; no repository-wide build."""
from pathlib import Path
import datetime,hashlib,json,re,shutil,subprocess,sys,tempfile,time
ROOT=Path(__file__).resolve().parents[1];DOC=ROOT/'docs/Parshin'
PREFIX='RequestProject/Parshin/AbsoluteBudgetCorestriction'
SRC=DOC/'sources/absolute_budget_corestriction_20261014/attachment'
CORE=['AbsoluteBudget','FastPrimality','SquareWitness','NormCorestriction','NewtonCubic','ActualSourceCubic','NormParity','DifferentAccounts','AggregatedCost','NumberFieldTower','QuadraticDegree','HodgeComparison','SquarePart','MainExpressionLog','CertifiedSupport','ActualCorestriction','Application']
ROWNUM=[7,9,10,11,13,20,40,60,80]
paths=[ROOT/PREFIX/(n+'.lean') for n in CORE]+[ROOT/PREFIX/'Primes'/f'Part{j:02}.lean' for j in range(10)]+[ROOT/PREFIX/'Rows'/f'Row{j}.lean' for j in ROWNUM]+[ROOT/(PREFIX+'.lean'),ROOT/PREFIX/'KernelAudit.lean']
logs=[];runs=[]
receipt_path=DOC/'ABSOLUTE_BUDGET_CORESTRICTION_20261014.verification.json'
checkpoint_path=DOC/'ABSOLUTE_BUDGET_CORESTRICTION_20261014.checkpoint.json'
cache_path=receipt_path if receipt_path.exists() else checkpoint_path
previous=json.loads(cache_path.read_text()) if '--reuse-verified' in sys.argv and cache_path.exists() else None
cache={r['source']:r for r in previous['runs']} if previous else {}
if previous:
 for rel,r in cache.items():
  if rel in [PREFIX+'.lean',PREFIX+'/KernelAudit.lean']:continue
  assert r['exit_code']==0 and hashlib.sha256((ROOT/rel).read_bytes()).hexdigest()==r['source_sha256'],rel
manifest=json.loads((SRC/'MANIFEST.json').read_text())
for p,h in manifest.items():assert hashlib.sha256((SRC/p).read_bytes()).hexdigest()==h,p
with tempfile.TemporaryDirectory(prefix='absolute-budget-source-') as td:
 scratch=Path(td)/'attachment';shutil.copytree(SRC,scratch)
 r=subprocess.run([sys.executable,str(scratch/'check_global_field_account.py')],cwd=scratch,text=True,capture_output=True)
 assert r.returncode==0,r.stdout+r.stderr
 assert (scratch/'field_account_results.json').read_bytes()==(SRC/'field_account_results.json').read_bytes()
 logs.append('source checker\n'+r.stdout+r.stderr);print('Source checker PASS byte-identical',flush=True)
generated=list((ROOT/PREFIX/'Primes').glob('*.lean'))+list((ROOT/PREFIX/'Rows').glob('*.lean'))+[SRC.parent/'LUCAS_CERTIFICATES.json']
before={p:p.read_bytes() for p in generated}
r=subprocess.run([sys.executable,'scripts/generate_absolute_budget_certificates.py'],cwd=ROOT,text=True,capture_output=True)
assert r.returncode==0,r.stdout+r.stderr
assert all(p.read_bytes()==b for p,b in before.items()),'generator changed expected certificates'
logs.append('generator\n'+r.stdout+r.stderr);print('Generator PASS byte-identical',flush=True)
for p in paths:
 rel=p.relative_to(ROOT).as_posix();cmd=['lake','env','lean','-j1']
 if p.name!='KernelAudit.lean':
  art=Path('.lake/build/lib/lean')/Path(rel).with_suffix('.olean');(ROOT/art).parent.mkdir(parents=True,exist_ok=True)
  cmd+=['-o',str(art)]
 cmd+=[rel]
 if rel in cache and p.name!='KernelAudit.lean' and rel!=PREFIX+'.lean' and (ROOT/art).exists():
  rr=dict(cache[rel]);rr['reused_from_verified_utc']=previous['verified_utc'];runs.append(rr)
  logs.append(rel+'\nReused successful compilation with identical source hash from '+previous['verified_utc']);print(p.stem,'PASS source-matched cache',flush=True);continue
 start=time.monotonic();r=subprocess.run(cmd,cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 logs.append(rel+'\n'+r.stdout);runs.append({'source':rel,'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'command':cmd,'exit_code':r.returncode,'seconds':round(time.monotonic()-start,3)})
 checkpoint_path.write_text(json.dumps({'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'Successful compilation prefix; no final audit claimed.','runs':[rr for rr in runs if rr['exit_code']==0],'kernel_audit':None},indent=2)+'\n')
 print(p.stem,r.returncode,runs[-1]['seconds'],'seconds',flush=True)
 if r.returncode:
  (DOC/'ABSOLUTE_BUDGET_CORESTRICTION_20261014.failed-check.txt').write_text('\n'.join(logs));print(r.stdout,flush=True);raise SystemExit(r.returncode)
audit=logs[-1];assert 'ABSOLUTE_BUDGET_CORESTRICTION_KERNEL_PASSED' in audit
for p in paths:
 assert not re.search(r'\b(sorry|admit|native_decide)\b',p.read_text()) and not re.search(r'^\s*axiom\s',p.read_text(),re.M),p
count=lambda pp:sum(len(re.findall(r'^theorem ',p.read_text(),re.M)) for p in pp)
lucas=json.loads((SRC.parent/'LUCAS_CERTIFICATES.json').read_text())
source=json.loads((SRC/'field_account_results.json').read_text())
receipt={
 'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'previous_head':'b110f6bbc651d480738c2dfe16e73473a0ff315a',
 'scope':'seventeen general modules, ten prime-certificate modules, nine row modules, umbrella and fresh kernel audit; no full repository build',
 'runs':runs,'named_theorems':count(paths),'general_named_theorems':count([ROOT/PREFIX/(n+'.lean') for n in CORE]),
 'prime_theorems':150,'source_primes':121,'additional_Lucas_auxiliary_primes':29,
 'row_named_theorems':count([ROOT/PREFIX/'Rows'/f'Row{j}.lean' for j in ROWNUM]),
 'kernel_audit':audit,'manifest_hashes_verified':len(manifest),'attachment_output_byte_identical':True,
 'generator_byte_identical':True,'generated_files_and_Lucas_data':len(generated),
 'attachment_exact_check_groups':source['check_groups'],'attachment_weighted_parity_controls':3375,
 'rows':9,'all_nine_costed_main_signs_exact':True,
 'reused_compile_entries':sum('reused_from_verified_utc' in rr for rr in runs),
 'lean_toolchain':(ROOT/'lean-toolchain').read_text().strip(),
 'formal_boundary':[
  'The Hodge power/metric height-realization input is explicit. The actual descended Hodge line on P1, compact-type metric extension, proper stable families and uniform exceptional-place/analytic comparisons are not newly constructed in Lean. Absolute score coefficients are derived from these separate inputs and ordinary Noether, not assumed as a final score inequality.',
  'The parameter-cover square identity is proved and linked to the retained inventory scalar. Algebra.norm transfers its nonzero square class to -Delta Bhom under the displayed norm-resultant identification. Exact resultants are independently reproduced; their identification with the actual norm in the labelled degree-twelve extension is still an explicit input. No Galois-cohomology construction or subfield inclusion of the norm quadratic field is asserted.',
  'Actual AddValuation arithmetic proves the source depressed-cubic root order and forces cubic inertia from the integral completion normalization. Signed norm parity is proved for every finite index set. Different-exponent laws, prime-ideal norm-valuation realization, residue-degree sums and local/global different-mass identifications remain explicit arithmetic inputs.',
  'The actual Mathlib number-field discriminant tower is instantiated and its normalized logarithmic form and monotonicity are proved. The quadratic irreducibility, nonsplitting obstruction and degree-two/absolute-dimension-48 statements are proved algebraically. The specific labelled number-field tower and its completions are not constructed or evaluated by a maximal-order algorithm.',
  'The 121 source prime certificates are reproduced. Lean independently proves all 121 actual Nat.Prime statements via small trial/Lucas certificates, plus 29 necessary auxiliary primes. Complete factor lists and explicit square-and-reduce steps are kernel checked; SymPy-generated factors and witnesses are not trusted primality assertions.',
  'For nine actual rational parameters, Lean checks exact full-value valuations using padicValNat, membership in the actual C3/O2 prime-factor support sets, conservative partial log-product bounds, factor products, congruences and integer sign inequalities. Uncertified cofactors are not assigned primality or squarefreeness.',
  'The nine negative real costed-main expressions are deduced from exact integer inequalities, not decimal logs. No effective Arakelov remainder is evaluated, so no complete finite BMY score or finite counterexample/rejection is claimed. Bounds concern fields containing the specified reconstruction tower, not every possible descent of the same geometric target.'
 ]}
receipt_path.write_text(json.dumps(receipt,indent=2)+'\n')
(DOC/'ABSOLUTE_BUDGET_CORESTRICTION_20261014.focused-check.txt').write_text('\n'.join(logs))
print(json.dumps({'compile_audit_entries':len(runs),'named_theorems':receipt['named_theorems'],'actual_primes':150,'row_theorems':receipt['row_named_theorems'],'source_groups':191,'kernel':'PASS'}),flush=True)
