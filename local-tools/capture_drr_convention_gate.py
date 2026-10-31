import pathlib,json,hashlib,datetime,sys
r=pathlib.Path.cwd();a=r/sys.argv[1];session=int(sys.argv[2]);rt=pathlib.Path('/workspace/shared/proof-runtime-20261012T0224')
b=json.loads((a/'SOURCE_BINDING.json').read_text());h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
start=json.loads((a/'LAUNCH.json').read_text())['started_utc'];now=datetime.datetime.now(datetime.timezone.utc).isoformat()
rows=[json.loads(s) for s in (rt/'logs/compiler-invocations.jsonl').read_text().splitlines()]
rows=[x for x in rows if x['cwd']==str(r) and start<=x['started_at_utc']<now]
assert len(rows)<=b['max_compiler_calls']
for p,v in (b['source_sha256']|b['configs']|b['unchanged_atomic_package_sha256']).items():assert h(r/p)==v,p
assert h(r/b['runner'])==b['runner_sha256']
for x in rows:
 assert x['source_unchanged'] and x['memory_mb']==6500 and x['threads']==1
 for p,v in x['source_sha256'].items():assert b['source_sha256'][str(pathlib.Path(p).relative_to(r))]==v
(a/'compiler-invocations.jsonl').write_text(''.join(json.dumps(x)+'\n' for x in rows))
t={'captured_utc':now,'session':session,'source_and_config_unchanged':True,'compiler_calls':len(rows),'passed_sources':[p for x in rows if x['exit_code']==0 for p in x['source_sha256']],'failed_sources':[p for x in rows if x['exit_code']!=0 for p in x['source_sha256']],'genuine_setup_exit':{p.name:int(p.read_text()) for p in a.glob('*-setup.exit')},'check_exit':{p.name:int(p.read_text()) for p in a.glob('*-check.exit')},'facades_checked':False}
marker=rt/'stop-before-next-source.json'
if marker.exists():
 m=json.loads(marker.read_text());assert rows and m['cwd']==str(r)
 assert all(m[k]==rows[-1][k] for k in ['cwd','command','source_sha256','started_at_utc','finished_at_utc','exit_code'])
 assert m['exit_code']!=0 and m['source_unchanged']
 dest=rt/'logs/captured-stop-markers'/f'jorgenson-{a.parent.name}-{a.name}-{session}.json';assert not dest.exists();marker.rename(dest)
 t['own_matching_marker_archived']=str(dest)
(a/'TERMINAL.json').write_text(json.dumps(t,indent=2)+'\n');print(json.dumps(t,indent=2))
