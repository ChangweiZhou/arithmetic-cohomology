#!/usr/bin/env python3
"""Replay exact checks in a fresh copy and require byte-identical certificates."""
from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys,tempfile,time
ROOT=Path(__file__).resolve().parent
manifest=json.loads((ROOT/'MANIFEST.json').read_text())
for path,expected in manifest.items():
    actual=hashlib.sha256((ROOT/path).read_bytes()).hexdigest()
    if actual!=expected:raise RuntimeError(f'hash mismatch: {path}')
outputs=['kzero_certificate.json','period_certificate.json','compatibility_orbits.json','theta_certificate.json']
started=time.monotonic()
with tempfile.TemporaryDirectory(prefix='parshin-kzero-replay-')as td:
    copy=Path(td)/'package';shutil.copytree(ROOT,copy)
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
    for script in ('check_kzero.py','check_theta.py'):
        result=subprocess.run([sys.executable,'-B',str(copy/script)],cwd=copy,env=env,
                              text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=120)
        if result.returncode:
            raise RuntimeError(f'{script} failed:\n{result.stdout}')
        print(f'{script}: PASS',flush=True)
    for name in outputs:
        if (copy/name).read_bytes()!=(ROOT/name).read_bytes():
            raise RuntimeError(f'output differs: {name}')
        print(f'{name}: byte-identical',flush=True)
print(json.dumps({'all_checks':'PASS','new_lattice_check_groups':29,
 'elliptic_lines_exhausted':63,'packet_kernels':576,
 'partition':[464,72,40],'even_theta_constants_certified':36,
 'theta_modulus_lower_bound':'1/2','seconds':round(time.monotonic()-started,3),
 'scope':'Exact computational certificates plus separately written geometric/analytic proofs; no Lean invocation or BMY score.'},indent=2))
