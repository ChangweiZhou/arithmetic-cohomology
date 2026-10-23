"""Restore the attached current source checkpoint; dry-run unless --apply."""
from pathlib import Path
import argparse,json,hashlib
p=argparse.ArgumentParser();p.add_argument('--root',required=True,type=Path);p.add_argument('--source',type=Path,default=Path(__file__).with_name('SOURCE_TEXT.json'));p.add_argument('--apply',action='store_true');a=p.parse_args();d=json.loads(a.source.read_text());root=a.root.resolve();changes=[]
for e in d['entries']:
 rel=Path(e['path']);dest=(root/rel).resolve()
 if rel.is_absolute() or '..' in rel.parts or not dest.is_relative_to(root):raise SystemExit('Unsafe path '+str(rel))
 s=d['contents'][e['path']]
 if hashlib.sha256(s.encode()).hexdigest()!=e['sha256']:raise SystemExit('Hash mismatch '+str(rel))
 if not dest.exists() or dest.read_bytes()!=s.encode():changes.append((dest,s))
print('Verified',len(d['entries']),'files; changed/missing:',len(changes),'checkpoint',d['base_commit'])
for dest,s in changes:
 print(dest.relative_to(root))
 if a.apply:dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(s.encode())
print('APPLIED' if a.apply else 'DRY RUN; save any unique remote work, then pass --apply')
