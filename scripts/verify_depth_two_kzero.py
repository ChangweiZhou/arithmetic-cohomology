#!/usr/bin/env python3
"""Reproduce the supplied checks and kernel-check the focused depth-two k=0 package."""
from pathlib import Path
import datetime,hashlib,json,re,shutil,subprocess,sys,tempfile,time
from concurrent.futures import ThreadPoolExecutor, as_completed
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[1];DOC=ROOT/'docs/Parshin';PREFIX='RequestProject/Parshin/DepthTwoKZero'
SRC=DOC/'sources/depth_two_kzero_20261017';TAG='DEPTH_TWO_KZERO_20261017'
CORE=['Data','Lattice','Period','FiniteFacts','ThetaData','OrbitData']
names=CORE+[f'Counts/Part{j}' for j in range(36)]+[f'BoundedChecks/Part{j}'for j in range(5)]+[f'TransportChecks/Part{j}'for j in range(36)]+['Transport','Counts','Completeness','IntegerEnumeration','GaussianClassification','LineLattice','Orbits','AnalyticBounds','ThetaBridge','Geometry']
paths=[ROOT/PREFIX/(n+'.lean') for n in names]+[ROOT/(PREFIX+'.lean'),ROOT/PREFIX/'KernelAudit.lean']
receipt_path=DOC/(TAG+'.verification.json');checkpoint=DOC/(TAG+'.checkpoint.json')
cache_path=receipt_path if receipt_path.exists() else checkpoint
old=json.loads(cache_path.read_text()) if '--reuse-verified' in sys.argv and cache_path.exists() else None
cache={r['source']:r for r in old['runs']} if old else {}
for rel,r in cache.items():
 if rel in [PREFIX+'.lean',PREFIX+'/KernelAudit.lean']:continue
 assert r['exit_code']==0 and hashlib.sha256((ROOT/rel).read_bytes()).hexdigest()==r['source_sha256'],rel
inherited_path=DOC/'DEPTH_TWO_PACKET_20261016.verification.json'
inherited=json.loads(inherited_path.read_text())
for rr in inherited['runs']:
 assert rr['exit_code']==0 and hashlib.sha256((ROOT/rr['source']).read_bytes()).hexdigest()==rr['source_sha256'],rr['source']
manifest=json.loads((SRC/'MANIFEST.json').read_text())
for p,h in manifest.items():assert hashlib.sha256((SRC/p).read_bytes()).hexdigest()==h,p
intake=json.loads((SRC/'SOURCE_INTAKE.json').read_text())
assert hashlib.sha256((SRC/'USER_NOTE.md').read_bytes()).hexdigest()==intake['user_note_sha256']
logs=[];runs=[]
python_path=__import__('os').environ.get('PARSHIN_PACKET_PYTHON','/private/tmp/parshin-depth-two-venv/bin/python')
if not Path(python_path).exists():python_path=sys.executable
r=subprocess.run([python_path,'-B','scripts/check_depth_two_kzero.py'],cwd=ROOT,text=True,capture_output=True)
assert r.returncode==0,r.stdout+r.stderr
logs.append('Source verification\n'+r.stdout+r.stderr);print('Original checks and corrected exact integer theta PASS',flush=True)
generated=[p for p in paths if '/Counts/' in str(p) or '/BoundedChecks/' in str(p) or '/TransportChecks/' in str(p) or p.stem in ['Data','Lattice','Period','FiniteFacts','ThetaData','OrbitData','LineLattice','Transport','Counts','Completeness']]
before={p:p.read_bytes() for p in generated}
r=subprocess.run([sys.executable,'-B','scripts/generate_depth_two_kzero.py'],cwd=ROOT,text=True,capture_output=True)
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
blocks=[p for p in paths if any('/'+folder+'/' in str(p) for folder in ['Counts','BoundedChecks','TransportChecks'])]
rest=[p for p in paths if p not in core_paths and p not in blocks]
for p in core_paths:
 if not record(compile_one(p)):raise SystemExit(1)
# Two independent kernel processes bound memory use and avoid a serial wait
# across the actual subgroup, intersection, and distinctness certificates.
with ThreadPoolExecutor(max_workers=2) as executor:
 futures=[executor.submit(compile_one,p) for p in blocks]
 for future in as_completed(futures):
  if not record(future.result()):
   for pending in futures:pending.cancel()
   raise SystemExit(1)
for p in rest:
 if not record(compile_one(p)):raise SystemExit(1)
audit=logs[-1];assert 'DEPTH_TWO_KZERO_KERNEL_PASSED' in audit
for p in paths:
 assert not re.search(r'\b(sorry|admit|native_decide)\b',p.read_text()) and not re.search(r'^\s*axiom\s',p.read_text(),re.M),p
count=lambda pp:sum(len(re.findall(r'^theorem ',p.read_text(),re.M)) for p in pp)
receipt={'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'previous_head':'5bd7f8b59ca95196436ba584d41d89666efd1d2b','scope':'Focused depth-two k=0 package; no full repository build','runs':runs,'named_theorems':count(paths),'kernel_audit':audit,'manifest_entries':len(manifest),'generator_files_byte_identical':len(generated),'source_receipt':json.loads((SRC/'REPRODUCTION.json').read_text()),'lean_toolchain':(ROOT/'lean-toolchain').read_text().strip(),'reused_compile_entries':sum('reused_from_verified_utc' in r for r in runs),'formal_boundary':json.loads((SRC/'FORMAL_BOUNDARY.json').read_text()),'provenance':json.loads((SRC/'SOURCE_INTAKE.json').read_text()),'full_repository_build':False,'inherited_packet_receipt_sha256':hashlib.sha256(inherited_path.read_bytes()).hexdigest(),'line_count':63,'kernel_count':576,'kernel_line_intersections':576*63,'principal_direction_partition':[464,72,40],'source_checker_sha256':hashlib.sha256((ROOT/'scripts/check_depth_two_kzero.py').read_bytes()).hexdigest(),'corrected_theta_sha256':hashlib.sha256((SRC/'corrected/theta_certificate.json').read_bytes()).hexdigest(),'rational_derivation_sha256':hashlib.sha256((ROOT/'scripts/derive_depth_two_kzero_lattices.py').read_bytes()).hexdigest(),'line_coordinates_sha256':hashlib.sha256((SRC/'LINE_COORDINATES.json').read_bytes()).hexdigest(),'lattice_data_sha256':hashlib.sha256((SRC/'LATTICE_DATA.json').read_bytes()).hexdigest(),'generator_sha256':hashlib.sha256((ROOT/'scripts/generate_depth_two_kzero.py').read_bytes()).hexdigest(),'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
receipt_path.write_text(json.dumps(receipt,indent=2)+'\n');(DOC/(TAG+'.focused-check.txt')).write_text('\n'.join(logs))
print(json.dumps({'compile_audit_entries':len(runs),'named_theorems':receipt['named_theorems'],'kernel':'PASS','classified_kernels':576,'source_assertion_groups':29}),flush=True)
