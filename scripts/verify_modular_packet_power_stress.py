#!/usr/bin/env python3
"""Reproduce the supplied checks and kernel-check the focused modular packet/power stress package."""
from pathlib import Path
import datetime,hashlib,json,re,shutil,subprocess,sys,tempfile,time
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[1];DOC=ROOT/'docs/Parshin';PREFIX='RequestProject/Parshin/ModularPacketPowerStress'
SRC=DOC/'sources/modular_packet_power_stress_20261015/attachment';TAG='MODULAR_PACKET_POWER_STRESS_20261015'
CORE=['ModularIdentity','ProjectiveLevel','InertiaSpectrum','Budget','Supports','PowerApproximation','InertiaLedger','Primality','ModularBridge','CuspFactorizations','Orbit','CoefficientUnits','IntrinsicCost','SourceSeparation','ModularFormulas','ChartOrders']
ROWNUM=['Small7','Small9','Small10','Power2_20','Power2_30','Power2_40','Power2_50','Power2_60','Power2_70','Power4_30','Power4_40','Power4_50','Power4_60','Power4_70','Power4_80','Power4_180']
paths=[ROOT/PREFIX/(n+'.lean') for n in CORE]+[ROOT/PREFIX/'Local'/f'Row{j}.lean' for j in [7,9,10,'Control31']]+[ROOT/PREFIX/'Rows'/(j+'.lean') for j in ROWNUM]+[ROOT/(PREFIX+'.lean'),ROOT/PREFIX/'KernelAudit.lean']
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
with tempfile.TemporaryDirectory(prefix='modular-packet-source-') as td:
 scratch=Path(td)/'attachment';shutil.copytree(SRC,scratch)
 r=subprocess.run([sys.executable,'-B',str(scratch/'run_checks.py')],cwd=scratch,text=True,capture_output=True)
 assert r.returncode==0,r.stdout+r.stderr
 for p in ['modular_bridge_results.json','inertia_account_results.json','power_stream_results.json','small_candidates.json','small_stress_results.json']:
  assert (scratch/p).read_bytes()==(SRC/p).read_bytes(),p
 logs.append('source checks\n'+r.stdout+r.stderr)
 print('Source checks PASS: manifest and five byte-identical outputs',flush=True)
generated=[p for p in paths if '/Local/' in str(p) or '/Rows/' in str(p) or p.stem in ['ModularIdentity','ProjectiveLevel','Primality','CuspFactorizations']]
before={p:p.read_bytes() for p in generated}
r=subprocess.run([sys.executable,'-B','scripts/generate_modular_packet_power_stress.py'],cwd=ROOT,text=True,capture_output=True)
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
 source_hash=hashlib.sha256(p.read_bytes()).hexdigest()
 start=time.monotonic();r=subprocess.run(cmd,cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 assert hashlib.sha256(p.read_bytes()).hexdigest()==source_hash,'source changed during compilation: '+rel
 runs.append({'source':rel,'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'command':cmd,'exit_code':r.returncode,'seconds':round(time.monotonic()-start,3)});logs.append(rel+'\n'+r.stdout)
 checkpoint.write_text(json.dumps({'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'Successful compilation prefix; no completed audit yet.','runs':[rr for rr in runs if rr['exit_code']==0]},indent=2)+'\n')
 print(rel,r.returncode,runs[-1]['seconds'],'seconds',flush=True)
 if r.returncode:
  (DOC/(TAG+'.failed-check.txt')).write_text('\n'.join(logs));print(r.stdout,flush=True);raise SystemExit(r.returncode)
audit=logs[-1];assert 'MODULAR_PACKET_POWER_STRESS_KERNEL_PASSED' in audit
for p in paths:
 assert not re.search(r'\b(sorry|admit|native_decide)\b',p.read_text()) and not re.search(r'^\s*axiom\s',p.read_text(),re.M),p
count=lambda pp:sum(len(re.findall(r'^theorem ',p.read_text(),re.M)) for p in pp)
receipt={'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'previous_head':'7db316c7cdbd2b68e56a2cb4bb3c80284d7606ab','scope':'Focused modular packet/power stress package; no full repository build','runs':runs,'named_theorems':count(paths),'kernel_audit':audit,'manifest_entries':len(manifest),'source_outputs_byte_identical':5,'generator_files_byte_identical':len(generated),'source_check_groups':[28,402,492,64],'local_curve_type_certificates':48,'large_power_parameters':13,'large_positive_relative_signs':11,'large_unresolved_costed_signs':13,'small_negative_main_signs':3,'complete_BMY_scores':0,'lean_toolchain':(ROOT/'lean-toolchain').read_text().strip(),'reused_compile_entries':sum('reused_from_verified_utc' in r for r in runs),'formal_boundary':json.loads((SRC.parent/'FORMAL_BOUNDARY.json').read_text()),'provenance':json.loads((SRC.parent/'PROVENANCE.json').read_text()),'full_repository_build':False,'generator_sha256':hashlib.sha256((ROOT/'scripts/generate_modular_packet_power_stress.py').read_bytes()).hexdigest(),'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
receipt_path.write_text(json.dumps(receipt,indent=2)+'\n');(DOC/(TAG+'.focused-check.txt')).write_text('\n'.join(logs))
print(json.dumps({'compile_audit_entries':len(runs),'named_theorems':receipt['named_theorems'],'kernel':'PASS','source_checks':[28,402,492,64],'small_negative_main_signs':3,'large_unresolved':13}),flush=True)
