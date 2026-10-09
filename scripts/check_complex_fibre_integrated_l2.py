from pathlib import Path
import datetime, hashlib, json, os, re, subprocess, sys
repo=Path('/Users/pencilbard/Documents/arithmetic_cohomology')
report=repo/'docs/DRR_INTEGRATED_L2_2026-10-08.verification.json'
log=repo/'docs/DRR_INTEGRATED_L2_2026-10-08.focused-check.txt'
module='RequestProject.Archimedean.ComplexFibreIntegratedL2Audit'
seed=repo/(module.replace('.', '/')+'.lean')
def uncomment(s):
 out=[]; i=0; depth=0
 while i<len(s):
  if s[i:i+2]=='/-': depth+=1; i+=2
  elif depth and s[i:i+2]=='-/': depth-=1; i+=2
  elif depth:
   if s[i]=='\n': out.append('\n')
   i+=1
  elif s[i:i+2]=='--':
   n=s.find('\n',i); i=len(s) if n<0 else n
  else: out.append(s[i]); i+=1
 return ''.join(out)
closure={}; pending=[seed]
while pending:
 f=pending.pop(); name=str(f.relative_to(repo))
 if name in closure: continue
 code=uncomment(f.read_text()); closure[name]=f
 for line in re.findall(r'^\s*(?:public\s+)?import\s+(.+)$',code,re.M):
  for imp in line.split():
   q=repo/(imp.replace('.', '/')+'.lean')
   if q.exists(): pending.append(q)
def hashp(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def hashes(paths): return {str(p.relative_to(repo)):hashp(p) for p in sorted(paths)}
sources=hashes(closure.values())
config=hashes([repo/n for n in ['lakefile.toml','lake-manifest.json','lean-toolchain']])
chainpaths=[Path('/Users/pencilbard/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean'),repo/'.verification/fixed-model-build/toolchain/bin/lean',Path('/private/tmp/parshin-sparkie-merge-prep/compile-runtime/lean')]
chain={str(p):hashp(p) for p in chainpaths}
upstream=repo/'RequestProject/Archimedean/Imported/EllipticPDE/upstream'
provenance=upstream/'FrechetKolmogorovProvenance.json'
licensed_sources=json.loads(provenance.read_text())
external_paths=[provenance,upstream/'LICENSE',upstream.parent/'NOTICE.txt']
for source in licensed_sources['original_sources']:
 original=upstream/source['archive']; data=original.read_bytes()
 assert hashlib.sha256(data).hexdigest()==source['source_sha256'], original
 assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==source['git_blob_sha'], original
 assert len(data)==source['bytes'], original
 external_paths.append(original)
external_hashes=hashes(external_paths)
for name,f in closure.items():
 code=uncomment(f.read_text())
 if re.search(r'\b(?:sorry|admit|sorryAx|native_decide)\b|^\s*(?:unsafe\s+)?axiom\s',code,re.M):
  raise RuntimeError('Forbidden proof placeholder/axiom in '+name)
command=['/Users/pencilbard/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lake','--no-cache','build',module]
start=datetime.datetime.now(datetime.timezone.utc).isoformat()
head_start=subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip()
env=os.environ.copy();env.update({'LAKE_OVERRIDE_LEAN':'true','LEAN_SYSROOT':str(repo/'.verification/fixed-model-build/toolchain')})
with log.open('w') as stream: result=subprocess.run(command,cwd=repo,stdout=stream,stderr=subprocess.STDOUT,env=env)
s=log.read_text()
unchanged=(sources==hashes(closure.values()) and config==hashes([repo/n for n in config]) and chain=={str(p):hashp(p) for p in chainpaths} and external_hashes==hashes(external_paths))
counts={name:int(n) for name,n in re.findall(r'DRR_INTEGRATED_L2_MODULE (\S+) (\d+)',s)}
# Lake replay also includes the audit's literal guard text in the elaboration;
# require the emitted marker and actual four nonempty module counts.
axioms=re.findall(r'DRR_INTEGRATED_L2_AXIOMS (\[[^\n]+\])',s)
jobs=re.findall(r'Build completed successfully \((\d+) jobs\)',s)
totals=re.findall(r'DRR_INTEGRATED_L2_TOTAL_DECLARATIONS (\d+)',s)
passed=result.returncode==0 and 'PANIC' not in s and unchanged and len(counts)==4 and bool(totals) and 'DRR_INTEGRATED_L2_KERNEL_PASSED' in s
passed=passed and int(totals[-1])==sum(counts.values())
receipt={'environment':{'LAKE_OVERRIDE_LEAN':'true','LEAN_SYSROOT':str(repo/'.verification/fixed-model-build/toolchain')},'head_at_start':head_start,'head_at_end':subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip(),'scope':'Finite integrals of original global section and original dbar energies with actual constructed partition, area density and Hermitian metric; scalar energy positive definite and normSq homogeneous; actual integrable Hermitian pairing and integrated inner product; its Hilbert completion with dense injective isometric smooth embedding and norm squared equal literal scalar energy. Independence from partition, completed original global dbar operator closed range/Hodge/GAGA/Quillen/full DRR remain open.','command':command,'started_at_utc':start,'completed_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'exit_code':result.returncode,'jobs':int(jobs[-1]) if jobs else None,'kernel_audit':{'module_counts':counts,'declarations':int(totals[-1]) if totals else None,'axioms':axioms[-1] if axioms else None,'all_new_declarations_kernel_checked':passed},'local_import_closure_hashes':sources,'config_hashes':config,'compiler_execution_chain_sha256':chain,'source_scan':{'files':len(closure),'forbidden_placeholders':0},'source_config_compiler_hashes_unchanged':unchanged,'log':str(log.relative_to(repo)),'log_sha256':hashp(log),'compiler_threads':1,'maximum_compiler_processes':2,'passed':passed}
receipt['licensed_source_archive_hashes']=external_hashes
receipt['upstream_commit']=licensed_sources['commit']
report.write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:receipt[k] for k in ['passed','exit_code','jobs','kernel_audit','source_scan','source_config_compiler_hashes_unchanged']},indent=2))
if not passed: print(s[-6500:]);sys.exit(1)
