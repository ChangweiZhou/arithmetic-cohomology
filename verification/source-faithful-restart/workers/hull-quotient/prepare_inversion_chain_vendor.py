#!/usr/bin/env python3
"""Pin the exact corrected source-chain import closure; never mutate primary package caches."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,re,subprocess
HERE=Path(__file__).resolve().parent
PROJECT=HERE.parents[3]
UPDATED=Path('/Users/pencilbard/.codex/worktrees/cor312-upstream/Mochizuki project')
UPSTREAM=UPDATED/'.lake/packages/formal-schemes'
VENDOR=HERE/'vendor/inversion-chain'
TARGET='FormalSchemes.TateChainInvGlue'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rev(p):return subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()
def mathlib(p):return next(x['rev']for x in json.loads((p/'lake-manifest.json').read_text())['packages']if x['name']=='mathlib')
assert (PROJECT/'lean-toolchain').read_bytes()==(UPDATED/'lean-toolchain').read_bytes()
assert mathlib(PROJECT)==mathlib(UPDATED)
order=[];visiting=set();done=set();dependencies={}
def visit(m):
 if m in done:return
 if m in visiting:raise RuntimeError('Import cycle '+m)
 visiting.add(m)
 p=UPSTREAM/Path(m.replace('.','/')).with_suffix('.lean')
 imports=re.findall(r'^import\s+(\S+)',p.read_text(),re.M)
 dependencies[m]=imports
 for dep in imports:
  if dep.startswith('FormalSchemes.'):visit(dep)
  elif not dep.startswith('Mathlib.'):raise RuntimeError('Unexpected external import '+dep)
 visiting.remove(m);done.add(m);order.append(m)
visit(TARGET)
assert len(order)==59,len(order)
records=[]
for m in order:
 r=Path(m.replace('.','/')).with_suffix('.lean');source=UPSTREAM/r;dest=VENDOR/r
 dest.parent.mkdir(parents=True,exist_ok=True)
 if dest.exists()and dest.read_bytes()!=source.read_bytes():raise RuntimeError('Existing vendor differs: '+m)
 dest.write_bytes(source.read_bytes())
 records.append({'module':m,'source':str(source),'source_sha256':sha(source),'vendor_sha256':sha(dest),'imports':dependencies[m]})
manifest={'scope':'UNCHANGED genuine corrected inversion-glued formal Tate chain import closure only. This dependency does not identify original E_q or source formal logarithmic/Kummer geometry. No primary package/caches modified.','prepared_at':datetime.now(timezone.utc).isoformat(),'target':TARGET,'count':len(order),'upstream_package_commit':rev(UPSTREAM),'lean_toolchain':(PROJECT/'lean-toolchain').read_text().strip(),'mathlib_rev':mathlib(PROJECT),'mathlib_toolchain_sha256':sha(PROJECT/'lean-toolchain'),'records':records}
(HERE/'inversion-chain-vendor-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(f'PINNED {len(order)} unchanged upstream modules; no compilation performed')
