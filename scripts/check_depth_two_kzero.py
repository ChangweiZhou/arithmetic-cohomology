#!/usr/bin/env python3
"""Preserve and replay the supplied source, then audit the integer-sign correction."""
from pathlib import Path
import hashlib,json,subprocess,sys,tempfile,shutil
ROOT=Path(__file__).resolve().parents[1];S=ROOT/'docs/Parshin/sources/depth_two_kzero_20261017'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
for name,h in json.loads((S/'MANIFEST.json').read_text()).items():assert sha(S/name)==h,name
packet=json.loads((ROOT/'docs/Parshin/sources/depth_two_packet_20261016/CERTIFICATE_DATA.json').read_text())
kzero=json.loads((S/'kzero_certificate.json').read_text())
assert packet['packet']==kzero['packet_indices'],'source packet order mismatch'
r=subprocess.run([sys.executable,'-B',str(S/'run_checks.py')],capture_output=True,text=True)
assert r.returncode==0,r.stdout+r.stderr
print(r.stdout,end='')
assert (S/'corrected/period_certificate.json').read_bytes()==(S/'period_certificate.json').read_bytes()
old=(S/'check_theta.py').read_text();fixed=(S/'corrected/check_theta.py').read_text()
expected=old.replace('sign=(-1)**(sum(n[i]*b[i]for i in range(3))+sum(a[i]*b[i]for i in range(3))//2)', 'sign=1 if (sum(n[i]*b[i]for i in range(3))+sum(a[i]*b[i]for i in range(3))//2)%2==0 else -1')
expected=expected.replace('def lower_abs(x):return max(x[0],-x[1],0)',"assert all(type(t) is int for t in (*re,*im)), 'noninteger endpoint'\n def lower_abs(x):return max(x[0],-x[1],0)")
assert expected==fixed,'correction scope changed'
with tempfile.TemporaryDirectory(prefix='kzero-integer-theta-') as td:
 p=Path(td);shutil.copytree(S/'corrected',p/'corrected')
 r=subprocess.run([sys.executable,'-B',str(p/'corrected/check_theta.py')],capture_output=True,text=True)
 assert r.returncode==0,r.stdout+r.stderr
 assert (p/'corrected/theta_certificate.json').read_bytes()==(S/'corrected/theta_certificate.json').read_bytes()
with tempfile.TemporaryDirectory(prefix='kzero-rational-lattices-') as td:
 r=subprocess.run([sys.executable,'-B',str(ROOT/'scripts/derive_depth_two_kzero_lattices.py'),'--output-dir',td],capture_output=True,text=True)
 assert r.returncode==0,r.stdout+r.stderr
 for name in ['LATTICE_DATA.json','LINE_COORDINATES.json']:
  assert (Path(td)/name).read_bytes()==(S/name).read_bytes(),name
d=json.loads((S/'corrected/theta_certificate.json').read_text());original=json.loads((S/'theta_certificate.json').read_text())
for row in d['rows']:
 for key in ['real_interval','imag_interval']:
  assert all(str(int(x))==x for x in row[key]);assert int(row[key][0])<=int(row[key][1])
 assert 20*int(row['lower_component_numerator'])>11*int(d['scale'])
assert len(d['rows'])==36
receipt={'source_manifest_entries':len(json.loads((S/'MANIFEST.json').read_text())), 'source_reproduction': 'byte-identical', 'correction': 'Replace negative-power sign exponentiation with integer parity and assert exact-int endpoints.', 'corrected_theta_reproduction':'byte-identical','corrected_rows':sum(a!=b for a,b in zip(d['rows'],original['rows'])),'even_characteristics':36,'corrected_theta_sha256':sha(S/'corrected/theta_certificate.json'),'original_theta_sha256':sha(S/'theta_certificate.json'),'claim_boundary':'Exact Python interval calculation; analytic theta-sum interpretation and infinite-tail soundness are explicit Lean interface premises.'}
(S/'REPRODUCTION.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
