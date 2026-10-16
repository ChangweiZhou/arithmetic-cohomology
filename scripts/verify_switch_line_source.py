#!/usr/bin/env python3
"""Reproduce the published experiment and compare an independent reconstruction."""
from pathlib import Path
import hashlib,json,subprocess,sys,datetime
ROOT=Path(__file__).resolve().parents[1]
SRC=ROOT/'docs/Parshin/sources/switch_line_thickness_20261016'
USER=ROOT/'docs/Parshin/sources/kernel_orbits_20261016/kernel_orbits_model.py'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
# Load only original definitions; the expensive standalone two-run program
# is separately reproduced below or reused from a source-matched receipt.
ns={'__file__':str(USER)}
exec(compile(USER.read_text().split('\nfor label, req in ')[0],str(USER),'exec'),ns)
before=(SRC/'MODEL.json').read_bytes()
r=subprocess.run([sys.executable,'-B','scripts/check_switch_line_thickness.py'],cwd=ROOT,text=True,capture_output=True,check=True)
assert (SRC/'MODEL.json').read_bytes()==before,'independent reconstruction changed'
d=json.loads(before)
def coordinate(x):
 out=0
 for i,j in enumerate([0,2,4,5,1,3]):out|=((x>>i)&1)<<j
 return out
assert all(coordinate(r['points'][x])==ns['ROTS'][g][coordinate(x)] for g,r in enumerate(d['rotations']) for x in range(64))
assert {frozenset(coordinate(x) for x in L) for L in d['lagrangians']}==set(ns['LAG'])
for g,r in enumerate(d['rotations']):
 Vc=ns['moved'](ns['ROTS'][g]);Vcperp=ns['perp'](Vc)
 for j,L in enumerate(d['lagrangians']):assert bool(r['split'][j])==ns['split'](frozenset(coordinate(x) for x in L),Vc,Vcperp)
receipt=SRC/'SOURCE_RECEIPT.json'
prior=json.loads(receipt.read_text()) if receipt.exists() and '--reuse-source' in sys.argv else None
out=SRC/'USER_SCRIPT_OUTPUT.txt'
if prior and prior['user_script_sha256']==sha(USER) and prior['user_output_sha256']==sha(out):
 reused=prior['verified_utc'];output=out.read_text()
else:
 run=subprocess.run([sys.executable,'-B',str(USER)],cwd=ROOT,text=True,capture_output=True,check=True,timeout=600)
 output=run.stdout;out.write_text(output);reused=None
for line in ['1152 ordered 4-tuples, monodromy group order 24:', '10368 ordered 4-tuples, monodromy group order 96:', '4320 ordered 4-tuples, monodromy group order 12:']:
 assert line in output,line
assert output.count('split kernels at cusps 1..4 (0, 0, 0, 0)')==6
checks={'coordinate_rotation_checks':32*64,'coordinate_lagrangian_checks':135,'split_definition_checks':32*135,'correct_relation_configurations':11520,'normalized_configurations':360,'conjugacy_representatives':24,'comparison_group12_configurations':4320,'comparison_all_mixed_kernels':54}
record={'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'user_script_commit':'31a209e85b3a550a217a8083bf7dafc82d6874bd','user_script_sha256':sha(USER),'user_output_sha256':sha(out),'independent_script_sha256':sha(ROOT/'scripts/check_switch_line_thickness.py'),'model_sha256':sha(SRC/'MODEL.json'),'checks':checks,'reused_original_run_utc':reused,'scope':'Exact finite-model computations; no actual-family monodromy realization, depth-two enumeration or full BMY score.'}
receipt.write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record,indent=2))
