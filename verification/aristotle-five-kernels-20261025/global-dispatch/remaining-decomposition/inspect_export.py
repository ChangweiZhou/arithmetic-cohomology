"""Read whitelisted regular text entries; never execute remote contents."""
from pathlib import Path,PurePosixPath
import hashlib,json,sys,tarfile,datetime,os
BASE=Path(__file__).resolve().parent.parent
receipt=Path(sys.argv[1]).resolve()
assert receipt.is_relative_to(BASE.resolve())
r=json.loads(receipt.read_text());archive=Path(r['retrieval']['path']).resolve()
assert archive.is_relative_to(BASE.resolve())
assert hashlib.sha256(archive.read_bytes()).hexdigest()==r['retrieval']['sha256']
allow=set(r.get('export_allowlist',[]))
assert allow or (r.get('no_new_task_artifacts') is True and r.get('remote_status') == 'FAILED' and not r.get('output_summary')), 'Set exact new-task export_allowlist; empty allowed only for reviewed FAILED/no-output export'
out=receipt.parent/'reviewed-source';out.mkdir(exist_ok=True);records=[];total=0
with tarfile.open(archive) as tar:
 members=tar.getmembers();assert len(members)<10000
 for m in members:
  p=PurePosixPath(m.name)
  assert not p.is_absolute() and '..' not in p.parts and not m.issym() and not m.islnk(),m.name
  assert m.isdir() or m.isfile(),m.name
  assert m.size<100_000_000,m.name
 for m in members:
  p=PurePosixPath(m.name)
  if m.name not in allow or not m.isfile() or p.suffix not in {'.lean','.md','.txt'} or any(part.startswith('.') for part in p.parts):continue
  assert m.size<2_000_000;mdata=tar.extractfile(m).read();mdata.decode('utf-8');total+=len(mdata);assert total<10_000_000
  dest=out.joinpath(*p.parts);assert dest.resolve().is_relative_to(out.resolve())
  dest.parent.mkdir(parents=True,exist_ok=True)
  if dest.exists():assert dest.read_bytes()==mdata
  else:dest.write_bytes(mdata)
  records.append({'archive_name':m.name,'saved':str(dest),'bytes':len(mdata),'sha256':hashlib.sha256(mdata).hexdigest()})
assert {e['archive_name'] for e in records}==allow, 'Missing expected new-task export; reconcile before accepting'
inspection={'observed_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'archive_sha256':r['retrieval']['sha256'],'safety':'All entries checked; traversal/symlink/hardlink/special entries rejected. Only bounded UTF8 regular lean/md/txt files read; hidden dependency trees skipped; no scripts or contents executed.','entries':records}
p=receipt.parent/'archive-inspection.json';t=p.with_suffix('.json.tmp');t.write_text(json.dumps(inspection,indent=2)+'\n');os.replace(t,p)
print(json.dumps(inspection,indent=2))
