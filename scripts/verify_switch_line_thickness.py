#!/usr/bin/env python3
"""Reproduce the supplied checks and kernel-check the focused switch line/thickness package."""
from pathlib import Path
import datetime,hashlib,json,re,shutil,subprocess,sys,tempfile,time
from concurrent.futures import ThreadPoolExecutor, as_completed
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[1];DOC=ROOT/'docs/Parshin';PREFIX='RequestProject/Parshin/SwitchLineThickness'
SRC=DOC/'sources/switch_line_thickness_20261016';TAG='SWITCH_LINE_THICKNESS_20261016'
CORE=['Score','LogicalGaps','Excess','OrderThree','LogarithmicPayoff','Ratio','OrbitCertificate','ModelData','ModelAction','NormalizerData','OrbitData','CompletenessData','WrongRelation','Mask']
names=CORE+[f'Normalizer/Part{j}' for j in range(7)]+['Normalizer']+[f'Classification/Part{j}' for j in range(8)]+['Normalization']+[f'Orbits/Part{j}' for j in range(6)]+[f'Completeness/Part{j}' for j in range(8)]+['BasisCompleteness','OrbitTheorem','Application']
paths=[ROOT/PREFIX/(n+'.lean') for n in names]+[ROOT/(PREFIX+'.lean'),ROOT/PREFIX/'KernelAudit.lean']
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
r=subprocess.run([sys.executable,'-B','scripts/verify_switch_line_source.py','--reuse-source'],cwd=ROOT,text=True,capture_output=True)
assert r.returncode==0,r.stdout+r.stderr
logs.append('Source verification\n'+r.stdout+r.stderr);print('Original script and independent reconstruction PASS',flush=True)
generated=[p for p in paths if any(x in str(p) for x in ['/Normalizer/','/Classification/','/Orbits/','/Completeness/']) or p.stem in ['ModelData','ModelAction','NormalizerData','OrbitData','CompletenessData','WrongRelation','Normalizer']]
before={p:p.read_bytes() for p in generated}
r=subprocess.run([sys.executable,'-B','scripts/generate_switch_line_thickness.py'],cwd=ROOT,text=True,capture_output=True)
assert r.returncode==0,r.stdout+r.stderr
assert all(p.read_bytes()==v for p,v in before.items()),'generator mismatch'
logs.append('Generator\n'+r.stdout+r.stderr);print('Generator PASS byte-identical',flush=True)
def compile_one(p):
 rel=p.relative_to(ROOT).as_posix();cmd=['lake','env','lean','-j1'];art=None
 if p.name!='KernelAudit.lean':
  art=Path('.lake/build/lib/lean')/Path(rel).with_suffix('.olean');(ROOT/art).parent.mkdir(parents=True,exist_ok=True);cmd+=['-o',str(art)]
 cmd+=[rel]
 if rel in cache and rel not in [PREFIX+'.lean',PREFIX+'/KernelAudit.lean'] and art and (ROOT/art).exists():
  rr=dict(cache[rel]);rr['reused_from_verified_utc']=old['verified_utc']
  return rr,rel+'\nReused identical successful source from '+old['verified_utc']
 source_hash=hashlib.sha256(p.read_bytes()).hexdigest()
 start=time.monotonic();r=subprocess.run(cmd,cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 assert hashlib.sha256(p.read_bytes()).hexdigest()==source_hash,'source changed during compilation: '+rel
 rr={'source':rel,'source_sha256':source_hash,'command':cmd,'exit_code':r.returncode,'seconds':round(time.monotonic()-start,3)}
 return rr,rel+'\n'+r.stdout

def record(result):
 rr,log=result;runs.append(rr);logs.append(log)
 checkpoint.write_text(json.dumps({'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'Successful focused entries; no completed audit yet.','runs':[r for r in runs if r['exit_code']==0]},indent=2)+'\n')
 print(rr['source'],rr['exit_code'],rr['seconds'],'seconds'+(' cached' if 'reused_from_verified_utc' in rr else ''),flush=True)
 if rr['exit_code']:
  (DOC/(TAG+'.failed-check.txt')).write_text('\n'.join(logs));print(log,flush=True)
 return rr['exit_code']==0

core_paths=[ROOT/PREFIX/(n+'.lean') for n in CORE]
blocks=[p for p in paths if any('/'+folder+'/' in str(p) for folder in ['Normalizer','Classification','Orbits','Completeness'])]
rest=[p for p in paths if p not in core_paths and p not in blocks]
for p in core_paths:
 if not record(compile_one(p)):raise SystemExit(1)
# Two independent kernel processes bound memory use and avoid a serial wait
# across the classification, conjugacy, orbit, and completeness certificates.
with ThreadPoolExecutor(max_workers=2) as executor:
 futures=[executor.submit(compile_one,p) for p in blocks]
 for future in as_completed(futures):
  if not record(future.result()):
   for pending in futures:pending.cancel()
   raise SystemExit(1)
for p in rest:
 if not record(compile_one(p)):raise SystemExit(1)
audit=logs[-1];assert 'SWITCH_LINE_THICKNESS_KERNEL_PASSED' in audit
for p in paths:
 assert not re.search(r'\b(sorry|admit|native_decide)\b',p.read_text()) and not re.search(r'^\s*axiom\s',p.read_text(),re.M),p
count=lambda pp:sum(len(re.findall(r'^theorem ',p.read_text(),re.M)) for p in pp)
receipt={'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'previous_head':'31a209e85b3a550a217a8083bf7dafc82d6874bd','scope':'Focused switch-line/thickness package; no full repository build','runs':runs,'named_theorems':count(paths),'kernel_audit':audit,'manifest_entries':len(manifest),'generator_files_byte_identical':len(generated),'source_receipt':json.loads((SRC/'SOURCE_RECEIPT.json').read_text()),'lean_toolchain':(ROOT/'lean-toolchain').read_text().strip(),'reused_compile_entries':sum('reused_from_verified_utc' in r for r in runs),'formal_boundary':json.loads((SRC/'FORMAL_BOUNDARY.json').read_text()),'provenance':json.loads((SRC/'PROVENANCE.json').read_text()),'full_repository_build':False,'generator_sha256':hashlib.sha256((ROOT/'scripts/generate_switch_line_thickness.py').read_bytes()).hexdigest(),'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
receipt_path.write_text(json.dumps(receipt,indent=2)+'\n');(DOC/(TAG+'.focused-check.txt')).write_text('\n'.join(logs))
print(json.dumps({'compile_audit_entries':len(runs),'named_theorems':receipt['named_theorems'],'kernel':'PASS','configurations':11520,'kernels':135,'wrong_relation_all_mixed':54}),flush=True)
