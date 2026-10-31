import pathlib,json,hashlib,datetime,subprocess,sys
r=pathlib.Path.cwd();a=r/sys.argv[1];rt=pathlib.Path('/workspace/shared/proof-runtime-20261012T0224')
b=json.loads((a/'SOURCE_BINDING.json').read_text());hashf=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert not (rt/'stop-before-next-source.json').exists()
for p,h in (b['source_sha256']|b['configs']|b['unchanged_atomic_package_sha256']).items():assert hashf(r/p)==h,p
assert hashf(r/b['runner'])==b['runner_sha256']
assert not (a/'LAUNCH.json').exists()
(a/'LAUNCH.json').write_text(json.dumps({'started_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'binding_sha256':hashf(a/'SOURCE_BINDING.json'),'max_compiler_calls':b['max_compiler_calls'],'scope':b['scope']},indent=2)+'\n')
for i,c in enumerate(b['checks'],1):
 assert not (rt/'stop-before-next-source.json').exists()
 for p,h in b['source_sha256'].items():assert hashf(r/p)==h,p
 pre=a/f'{i:02d}-setup.json';log=a/f'{i:02d}-setup.log'
 with pre.open('w') as out,log.open('w') as err:
  q=subprocess.run(['bash',str(rt/'setup-file-no-build.sh'),c['source']],stdout=out,stderr=err)
 (a/f'{i:02d}-setup.exit').write_text(str(q.returncode)+'\n')
 if q.returncode:
  print(log.read_text()[-10000:],flush=True);sys.exit(q.returncode)
 setup=json.loads(pre.read_text());assert isinstance(setup,dict)
 src=r/c['source'];head=src.read_text().split('/-!')[0]
 (a/f'{i:02d}-setup-binding.json').write_text(json.dumps({'source':c['source'],'source_sha256':hashf(src),'header_sha256':hashlib.sha256(head.encode()).hexdigest(),'setup_sha256':hashf(pre),'genuine_no_build_exit':0},indent=2)+'\n')
 if c['kind']=='producer':cmd=['bash',str(rt/'full-build.sh'),c['source'][:-5].replace('/','.')]
 else:cmd=['bash',str(rt/'check-file.sh'),c['source'],'--setup',str(pre)]
 with (a/f'{i:02d}-check.log').open('w') as out:
  q=subprocess.run(cmd,stdout=out,stderr=subprocess.STDOUT)
 (a/f'{i:02d}-check.exit').write_text(str(q.returncode)+'\n')
 print((a/f'{i:02d}-check.log').read_text()[-14000:],flush=True)
 if q.returncode:sys.exit(q.returncode)
(a/'gate.exit').write_text('0\n')
