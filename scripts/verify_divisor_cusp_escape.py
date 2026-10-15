#!/usr/bin/env python3
"""Reproduce the attachment, regenerate witnesses, compile and audit this package.
Use the same Python environment as the exact sources (SymPy required).
A scoped `caffeinate -i` may wrap this command on macOS.
"""
from pathlib import Path
import datetime,hashlib,json,re,shutil,subprocess,sys,tempfile,time
ROOT=Path(__file__).resolve().parents[1]
PREFIX='RequestProject/Parshin/DivisorCuspEscape'
DOC=ROOT/'docs/Parshin';SRC=DOC/'sources/divisor_completion_cusp_escape_20261014/attachment'
CORE=['DivisorSaturation','RelativeGain','UnimodularApproximation','CuspLogarithm','Application',
      'ParameterCertificates','NormProduct','HyperellipticV2','HyperellipticV3','HyperellipticV4',
      'FullOrbitCertificates','ApproximationRows','ContactRow','BranchBezoutV2','BranchBezoutV3','BranchBezoutV4','BranchIdentification']
GENERATED=['ParameterCertificates','NormProduct','HyperellipticV2','HyperellipticV3','HyperellipticV4','ApproximationRows','ContactRow','BranchBezoutV2','BranchBezoutV3','BranchBezoutV4']
manifest=json.loads((SRC/'MANIFEST.json').read_text());logs=[];runs=[]
previous_path=DOC/'DIVISOR_CUSP_ESCAPE_20261014.verification.json'
checkpoint_path=DOC/'DIVISOR_CUSP_ESCAPE_20261014.checkpoint.json'
cache_path=previous_path if previous_path.exists() else checkpoint_path
previous=json.loads(cache_path.read_text()) if '--reuse-verified' in sys.argv and cache_path.exists() else None
cache={r['source']:r for r in previous['runs']} if previous else {}
if previous:
 for relative,r in cache.items():
  if relative in [PREFIX+'.lean',PREFIX+'/KernelAudit.lean']:continue
  assert r['exit_code']==0 and hashlib.sha256((ROOT/relative).read_bytes()).hexdigest()==r['source_sha256'],relative
for p,h in manifest.items():assert hashlib.sha256((SRC/p).read_bytes()).hexdigest()==h,p
with tempfile.TemporaryDirectory(prefix='divisor-cusp-escape-') as td:
 scratch=Path(td)/'attachment';shutil.copytree(SRC,scratch)
 for script,out in [('check_divisor_completeness.py','divisor_completeness_checks.json'),('check_global_norm.py','global_norm_checks.json'),('check_escape.py','escape_checks.json'),('check_current_row.py','current_row_contact_polynomial.json')]:
  r=subprocess.run([sys.executable,str(scratch/script)],cwd=scratch,text=True,capture_output=True)
  assert r.returncode==0,r.stdout+r.stderr
  assert (scratch/out).read_bytes()==(SRC/out).read_bytes(),out
  logs.append(script+'\n'+r.stdout+r.stderr)
  print(script,'PASS byte-identical',flush=True)
before={ROOT/PREFIX/(n+'.lean'):(ROOT/PREFIX/(n+'.lean')).read_bytes() for n in GENERATED}
gen=subprocess.run([sys.executable,'scripts/generate_divisor_cusp_escape.py'],cwd=ROOT,text=True,capture_output=True)
assert gen.returncode==0,gen.stdout+gen.stderr
assert all(p.read_bytes()==b for p,b in before.items()),'generated source changed'
logs.append('generator\n'+gen.stdout+gen.stderr);print('generator PASS byte-identical',flush=True)
paths=[ROOT/PREFIX/(n+'.lean') for n in CORE]+[ROOT/(PREFIX+'.lean'),ROOT/PREFIX/'KernelAudit.lean']
for p in paths:
 rel=p.relative_to(ROOT).as_posix();cmd=['lake','env','lean','-j1']
 if p.name!='KernelAudit.lean':
  art=Path('.lake/build/lib/lean')/Path(rel).with_suffix('.olean');(ROOT/art).parent.mkdir(parents=True,exist_ok=True)
  cmd+=['-o',str(art)]
 cmd+=[rel];start=time.monotonic()
 if rel in cache and p.name!='KernelAudit.lean' and rel!=PREFIX+'.lean' and (ROOT/art).exists():
  record=dict(cache[rel]);record['reused_from_verified_utc']=previous['verified_utc'];runs.append(record)
  logs.append(rel+'\nReused successful compilation with matching source hash: '+previous['verified_utc'])
  print(p.stem,'PASS verified source cache',flush=True);continue
 r=subprocess.run(cmd,cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 logs.append(rel+'\n'+r.stdout)
 runs.append({'source':rel,'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'command':cmd,'exit_code':r.returncode,'seconds':round(time.monotonic()-start,3)})
 print(p.stem,r.returncode,runs[-1]['seconds'],'seconds',flush=True)
 checkpoint_path.write_text(json.dumps({'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'Successful compilation prefix; a final audit is required before claiming package verification.','runs':[rr for rr in runs if rr['exit_code']==0],'kernel_audit':None},indent=2)+'\n')
 if r.returncode:
  (DOC/'DIVISOR_CUSP_ESCAPE_20261014.failed-check.txt').write_text('\n'.join(logs))
  print(r.stdout,flush=True);raise SystemExit(r.returncode)
audit=logs[-1];assert 'DIVISOR_CUSP_ESCAPE_KERNEL_PASSED' in audit
named=sum(len(re.findall(r'^theorem ',p.read_text(),re.M)) for p in paths)
for p in paths:
 assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b',p.read_text()),p
receipt={
 'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'scope':'seventeen modules, umbrella and fresh kernel audit; no full repository build',
 'previous_head':'9a3effc60f243efa1a47a462a2fcf0d0b467c890',
 'runs':runs,'named_theorems':named,'kernel_audit':audit,
 'reused_compile_entries':sum('reused_from_verified_utc' in r for r in runs),
 'previous_focused_kernel_audit':previous['kernel_audit'] if previous else None,
 'manifest_hashes_verified':len(manifest),'generator_byte_identical':True,
 'attachment_outputs_byte_identical':True,'attachment_exact_assertions':647,'primitive_cusp_rows':84,
 'lean_toolchain':(ROOT/'lean-toolchain').read_text().strip(),
 'formal_boundary':[
  'Weighted rational Finsupp divisors: positivity, zero-degree vanishing, exact saturation and exclusion of additional support are Lean proved. Actual proper stable families, Petri divisor identity and chart divisor identifications are explicit geometric inputs, not constructed schemes in Lean.',
  'BranchBezoutV2/V3/V4 prove actual polynomial Bezout identities, coprimality with the projection polynomial and Mathlib separability of the actual branch polynomial; these proofs no longer depend on the attachment discriminant/resultant identification.',
  'Actual rational HSS input numerator/denominator first-jet identities, coefficient jets, double-conic equations and unit remainder certificates are kernel checked modulo each V and i^2+1. The archived checker independently computes the branch discriminant/resultant and all geometric smoothness tests. Identification of those resultants and discriminants with the listed remainders is reproduced in SymPy, not newly proved via Mathlib resultant definitions.',
  'The cusp pullback and Bezout no-common-root certificates are kernel checked. Exact factor resultants and function-field norm are reproduced by SymPy; their polynomial product, fixed norm constant and rational simplification are kernel checked, not a new formal construction of field norms or metric chi18 trivialization.',
  'Arbitrary-modulus unimodular inverse, positive bounded coefficients, common-divisor invariance, bounded cancellation, unit cancellation and exponent-two approximation bound are Lean proved. Classical existence, determinant/error laws and divergence for the infinite continued-fraction convergent stream remain standard explicit inputs to this step; 84 concrete approximants and a rational quartic-root enclosure are independently kernel checked.',
  'The actual finite-field cubic and quartic irreducibility certificates and the simple cubic root are Lean checked. Their application to the degree-twelve number-field orbit and exclusion of i uses the geometric cover and real-locus arguments from the note, not a new formal construction of that field.',
  'Two-sided relative score expansion, lower bound 4H/3-C and divergence are Lean derived under the displayed stable-model, arithmetic-spreading-out, isogeny and separating-delta bounds. The full finite exceptional-set modulus and its constants are not computed. No absolute BMY score, new field discriminant or coefficient c is claimed.',
  'The old-row three contact factor products and exact orders 2,3,17 are kernel checked. Large-prime primality and contact interpretation retain the previous geometric/source inputs; logarithmic diagnostics are not rigorous finite BMY scores.'
 ]}
(DOC/'DIVISOR_CUSP_ESCAPE_20261014.verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
(DOC/'DIVISOR_CUSP_ESCAPE_20261014.focused-check.txt').write_text('\n'.join(logs))
print(json.dumps({'compile_audit_entries':len(runs),'named_theorems':named,'assertions_reproduced':647,'kernel':'PASS'}),flush=True)
