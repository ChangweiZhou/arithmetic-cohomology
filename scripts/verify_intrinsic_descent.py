#!/usr/bin/env python3
"""Reproduce the supplied checks and kernel-check the focused intrinsic package."""
from pathlib import Path
import datetime,hashlib,json,re,shutil,subprocess,sys,tempfile,time
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[1];DOC=ROOT/'docs/Parshin';PREFIX='RequestProject/Parshin/IntrinsicDescent'
SRC=DOC/'sources/intrinsic_descent_20261015/attachment';TAG='INTRINSIC_DESCENT_20261015'
CORE=['CertificateAlgebra','Deck/Group','Model','CoefficientUnits','ModuliStabilizer','InertiaObstruction','EvenRamification','OddDiscriminant','UnitSupport','CoefficientSupport','Specialization','LocalCriterion','AffineQuartic','UnitSource','IntrinsicFieldCost','Application']
ROWNUM=[7,9,10,11,13,20,40,60,80]
paths=[ROOT/PREFIX/(n+'.lean') for n in CORE]+[ROOT/PREFIX/'Deck'/f'G{j:02}.lean' for j in range(12)]+[ROOT/PREFIX/'Local'/f'Row{j}.lean' for j in ROWNUM]+[ROOT/PREFIX/'Rows'/f'Row{j}.lean' for j in ROWNUM]+[ROOT/(PREFIX+'.lean'),ROOT/PREFIX/'KernelAudit.lean']
receipt_path=DOC/(TAG+'.verification.json');checkpoint=DOC/(TAG+'.checkpoint.json')
cache_path=receipt_path if receipt_path.exists() else checkpoint
old=json.loads(cache_path.read_text()) if '--reuse-verified' in sys.argv and cache_path.exists() else None
cache={r['source']:r for r in old['runs']} if old else {}
for rel,r in cache.items():
 if rel in [PREFIX+'.lean',PREFIX+'/KernelAudit.lean']:continue
 assert r['exit_code']==0 and hashlib.sha256((ROOT/rel).read_bytes()).hexdigest()==r['source_sha256'],rel
manifest=json.loads((SRC/'MANIFEST.json').read_text())
for p,h in manifest.items():assert hashlib.sha256((SRC/p).read_bytes()).hexdigest()==h,p
logs=[];runs=[]
with tempfile.TemporaryDirectory(prefix='intrinsic-descent-source-') as td:
 scratch=Path(td)/'attachment';shutil.copytree(SRC,scratch)
 r=subprocess.run([sys.executable,'-B',str(scratch/'run_checks.py')],cwd=scratch,text=True,capture_output=True)
 assert r.returncode==0,r.stdout+r.stderr
 for p in ['deck_result.json','deck_certificates.json','local_moduli_results.json','arithmetic_results.json','checks.log']:
  assert (scratch/p).read_bytes()==(SRC/p).read_bytes(),p
 logs.append('source checks\n'+r.stdout+r.stderr)
 print('Source checks PASS: manifest and five byte-identical outputs',flush=True)
generated=[p for p in paths if '/Deck/' in str(p) or '/Local/' in str(p) or '/Rows/' in str(p) or p.name=='Model.lean']
before={p:p.read_bytes() for p in generated}
r=subprocess.run([sys.executable,'-B','scripts/generate_intrinsic_descent.py'],cwd=ROOT,text=True,capture_output=True)
assert r.returncode==0,r.stdout+r.stderr
assert all(p.read_bytes()==v for p,v in before.items()),'generator mismatch'
logs.append('generator\n'+r.stdout+r.stderr);print('Generator PASS byte-identical',flush=True)
for p in paths:
 rel=p.relative_to(ROOT).as_posix();cmd=['lake','env','lean','-j1']
 if p.name!='KernelAudit.lean':
  art=Path('.lake/build/lib/lean')/Path(rel).with_suffix('.olean');(ROOT/art).parent.mkdir(parents=True,exist_ok=True);cmd+=['-o',str(art)]
 cmd+=[rel]
 if rel in cache and rel not in [PREFIX+'.lean',PREFIX+'/KernelAudit.lean'] and (ROOT/art).exists():
  rr=dict(cache[rel]);rr['reused_from_verified_utc']=old['verified_utc'];runs.append(rr);logs.append(rel+'\nReused identical successful source from '+old['verified_utc']);print(p.stem,'PASS source-matched cache',flush=True);continue
 start=time.monotonic();r=subprocess.run(cmd,cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 runs.append({'source':rel,'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'command':cmd,'exit_code':r.returncode,'seconds':round(time.monotonic()-start,3)});logs.append(rel+'\n'+r.stdout)
 checkpoint.write_text(json.dumps({'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'Successful compilation prefix; no completed audit yet.','runs':[rr for rr in runs if rr['exit_code']==0]},indent=2)+'\n')
 print(rel,r.returncode,runs[-1]['seconds'],'seconds',flush=True)
 if r.returncode:
  (DOC/(TAG+'.failed-check.txt')).write_text('\n'.join(logs));print(r.stdout,flush=True);raise SystemExit(r.returncode)
audit=logs[-1];assert 'INTRINSIC_DESCENT_KERNEL_PASSED' in audit
for p in paths:
 assert not re.search(r'\b(sorry|admit|native_decide)\b',p.read_text()) and not re.search(r'^\s*axiom\s',p.read_text(),re.M),p
count=lambda pp:sum(len(re.findall(r'^theorem ',p.read_text(),re.M)) for p in pp)
receipt={'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'previous_head':'c86083530b1b1ff68a94e020a4b2f387eb810e2a','scope':'Focused intrinsic descent package; no full repository build','runs':runs,'named_theorems':count(paths),'kernel_audit':audit,'manifest_entries':len(manifest),'source_outputs_byte_identical':5,'generator_files_byte_identical':len(generated),'deck_source_checks':181,'local_curve_type_certificates':108,'arithmetic_source_assertions':185,'recursive_source_primes':121,'exact_negative_unit_main_expressions':9,'new_small_witness_primes':[43,457],'lean_toolchain':(ROOT/'lean-toolchain').read_text().strip(),'reused_compile_entries':sum('reused_from_verified_utc' in r for r in runs),'formal_boundary':[
 'The twelve Gaussian rational matrices, multiplication table, A4 isomorphism, parameter preservation, eleven exact contact Bezout identities and arithmetic specialization no-pole/distinct-image arguments are proved. The specific labelled degree-twelve field/cover and its identification with the resulting field automorphisms remain explicit realizations; no blanket full-degree claim for arbitrary rational specializations is made.',
 'The local certificates evaluate the actual archived HSS ring polynomials and first jets at all 108 Mobius images, check all denominator inverses, contact jets, primitive source equations, and polynomial Bezout identities including reversed/infinity charts. The affine plane-quartic gradient criterion is proved algebraically. Proper stable-model construction/Hensel interpretation, smooth-plane-quartic nonhyperellipticity and geometric isomorphism invariance of the reduction types remain geometric inputs.',
 'Trivial stabilizer follows from independent contact/plane reduction interpretations. The full absolute stabilizer kernel and actual infinite-Galois fixed-field correspondence give containment in every field of definition. Complete generic contact inventory and finiteness of proper closed equality loci on the stable parameter curve remain geometric inputs; no effective generic exception bound is computed.',
 'Faithful canonical projective action forbids minus identity; the twisting-cocycle argument forces even ramification for stable forms. Realization of the HSS polarized comparison, Tate/canonical action faithfulness, potential good reduction and finite-unipotent inertia triviality are explicit geometric/representation-theoretic inputs. No assertion that the particular reconstruction quadratic is contained in every stable field is made.',
 'Universal completion sums cancel the arbitrary relative degree r and give the 1/24 normalized unit-contact cost. Actual odd discriminant factorization and its bound by the total are proved. Odd unramifiedness of F(i)/F, primewise different identities, norm-valuation/completion and degree realizations remain explicit arithmetic inputs. No subtraction of a dyadic log2 allowance is used.',
 'Actual homogeneous leading/constant coefficients and coprimality prove the fixed exceptional support {5,7,17,41,97,113}. All nine exact padicValNat orders and unit-support inclusions are proved, reusing the preceding actual prime/cusp theorems and proving the new small witnesses. Negative real main expressions follow from exact integer signs; no effective Arakelov remainder or complete finite BMY score is computed.',
 'No independent upper bound for polynomial square parts, smaller new geometric target, general BMY theorem, Ceresa identity or coefficient c is assumed or proved.'
]}
receipt_path.write_text(json.dumps(receipt,indent=2)+'\n');(DOC/(TAG+'.focused-check.txt')).write_text('\n'.join(logs))
print(json.dumps({'compile_audit_entries':len(runs),'named_theorems':receipt['named_theorems'],'kernel':'PASS','source_checks':[181,108,185],'negative_main_signs':9}),flush=True)
