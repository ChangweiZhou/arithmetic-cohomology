#!/usr/bin/env python3
"""Guarded source-only import repair for the pinned Claude consolidation; never builds Lean."""
from pathlib import Path
import argparse, hashlib, json, re, subprocess, tomllib

def sha(data): return hashlib.sha256(data).hexdigest()
def blob(data): return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def safe(root, relative):
    p=(root/relative).resolve()
    if not p.is_relative_to(root.resolve()): raise ValueError('Path escapes root: '+relative)
    return p

def patch_lake(text, names):
    parsed=tomllib.loads(text)
    libs=[x for x in parsed.get('lean_lib',[]) if x.get('name')=='FaltingsRR']
    if len(libs)!=1 or libs[0].get('srcDir')!='rr': raise ValueError('Unexpected FaltingsRR library layout')
    roots=libs[0].get('roots',[])
    new=roots+sorted(set(names)-set(roots))
    blocks=re.split(r'(?=^\[\[lean_lib\]\])',text,flags=re.M)
    selected=[i for i,b in enumerate(blocks) if re.search(r'^name\s*=\s*"FaltingsRR"\s*$',b,re.M)]
    if len(selected)!=1: raise ValueError('Ambiguous FaltingsRR section')
    i=selected[0]; b,count=re.subn(r'^roots\s*=\s*\[[^\]]*\]', 'roots = '+json.dumps(new),blocks[i],count=1,flags=re.M)
    if count!=1: raise ValueError('Missing or unsupported roots declaration')
    blocks[i]=b; result=''.join(blocks)
    updated=[x for x in tomllib.loads(result)['lean_lib'] if x['name']=='FaltingsRR'][0]
    if updated['roots']!=new: raise ValueError('Library root patch verification failed')
    return result

def plan(target, package, inventory):
    # Validate every existing chosen owner before writing anything. This does not certify type compatibility.
    for item in inventory['existing_owner_pins']:
        p=safe(target,item['path'])
        if not p.is_file() or blob(p.read_bytes())!=item['git_blob_sha1']:
            raise ValueError('Selected dependency changed or absent: '+item['path'])
    lake=safe(target,'lakefile.toml'); raw=lake.read_bytes()
    if blob(raw)!=inventory['lakefile_git_blob_sha1']: raise ValueError('lakefile.toml differs from pinned consolidation')
    writes=[]; new_modules=[]
    for item in inventory['recovered_sources']:
        source=safe(package,item['package_path']); data=source.read_bytes()
        if sha(data)!=item['source_sha256']: raise ValueError('Recovery source hash mismatch: '+item['module'])
        dest=safe(target,item['target_path'])
        if dest.exists(): raise ValueError('Refusing to overwrite existing owner: '+item['target_path'])
        writes.append((dest,data))
        if item['target_path'].startswith('rr/'): new_modules.append(item['module'])
    if inventory.get('unresolved_imports'): raise ValueError('Recovery closure still has unresolved imports')
    writes.append((lake,patch_lake(raw.decode(),new_modules).encode()))
    return writes

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target',required=True,type=Path)
    parser.add_argument('--apply',action='store_true',help='Write only missing recovered sources and extend rr library roots; default is validation/dry-run')
    args=parser.parse_args(); package=Path(__file__).resolve().parent
    inventory=json.loads((package/'INSTALL_MANIFEST.json').read_text())
    head=subprocess.check_output(['git','-C',str(args.target),'rev-parse','HEAD'],text=True).strip()
    if head!=inventory['target_commit']: raise SystemExit('Refusing changed base; expected '+inventory['target_commit']+', got '+head)
    writes=plan(args.target,package,inventory)
    for path,data in writes: print(('WRITE ' if args.apply else 'WOULD WRITE ')+str(path.relative_to(args.target.resolve())))
    if args.apply:
        # All paths/hashes/closure were checked first. No existing Lean module is replaced.
        for path,data in writes:
            path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(data)
        print('Applied source-only repair. No Lean compilation, proof acceptance, git commit or push was performed.')
    else: print('Dry run passed. Use --apply to write. Unfinished recovery sources are never installed by this helper.')
if __name__=='__main__': main()
