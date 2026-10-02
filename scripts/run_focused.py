#!/usr/bin/env python3
"""Run exactly one explicit Lean source with progress, logs and exit evidence."""
import argparse, datetime, fcntl, hashlib, json, os, re, resource, shutil, signal, subprocess, time
from pathlib import Path
p=argparse.ArgumentParser(); p.add_argument('source'); p.add_argument('--slot',type=int,choices=[1,2],default=1); p.add_argument('--cached-env',action='store_true'); p.add_argument('--import-cache',action='store_true'); a=p.parse_args()
root=Path.cwd(); source=root/a.source
assert source.is_file() and source.suffix=='.lean' and not Path(a.source).is_absolute() and '..' not in Path(a.source).parts
home=Path(__file__).resolve().parent; out=root/'verification/focused-runs'; out.mkdir(parents=True,exist_ok=True)
stamp=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S'); name=source.stem+'-'+stamp
record=out/(name+'.json'); log=out/(name+'.log'); source_hash=hashlib.sha256(source.read_bytes()).hexdigest()
def inputs():
    hashes={}; todo=[source]
    while todo:
        path=todo.pop(); rel=str(path.relative_to(root))
        if rel in hashes: continue
        content=path.read_bytes(); hashes[rel]=hashlib.sha256(content).hexdigest()
        for line in content.decode(errors='replace').splitlines():
            m=re.match(r'^\s*(?:public\s+)?import\s+(.+)',line)
            if m:
                for mod in m.group(1).split('--')[0].split():
                    dep=root/(mod.replace('.','/')+'.lean')
                    if dep.is_file(): todo.append(dep)
    for f in ['lean-toolchain','lake-manifest.json','lakefile.toml']:
        hashes[f]=hashlib.sha256((root/f).read_bytes()).hexdigest()
    return hashes
input_hashes=inputs(); input_hash=hashlib.sha256(json.dumps(input_hashes,sort_keys=True).encode()).hexdigest()
def save(data):
    tmp=record.with_suffix('.tmp'); tmp.write_text(json.dumps(data,indent=2)+'\n'); os.replace(tmp,record)
def mem_available():
    return int(next(x.split()[1] for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')))*1024
def process_metrics(pid):
    rows=[]; pending=[pid]; seen=set(); hz=os.sysconf('SC_CLK_TCK'); page=os.sysconf('SC_PAGE_SIZE')
    while pending:
        p=pending.pop()
        if p in seen: continue
        seen.add(p)
        try:
            raw=Path(f'/proc/{p}/stat').read_text(); fs=raw[raw.rfind(')')+2:].split()
            row={'pid':p,'comm':raw[raw.find('(')+1:raw.rfind(')')],'state':fs[0],'cpu_user_seconds':int(fs[11])/hz,'cpu_system_seconds':int(fs[12])/hz,'rss_bytes':int(fs[21])*page,'minor_faults':int(fs[7]),'major_faults':int(fs[9])}
            row['io']={k:int(v.strip()) for k,v in (x.split(':',1) for x in Path(f'/proc/{p}/io').read_text().splitlines())}
            rows.append(row)
            for children in Path(f'/proc/{p}/task').glob('*/children'):
                try: pending.extend(map(int,children.read_text().split()))
                except OSError: pass
        except (OSError,ValueError,IndexError): pass
    return rows
slot_path=home/('compiler.lock' if a.slot==1 else 'compiler-2.lock')
other_path=home/('compiler-2.lock' if a.slot==1 else 'compiler.lock')
with slot_path.open('a') as lock:
    with (home/'compiler-admission.lock').open('a') as admission:
        fcntl.flock(admission,fcntl.LOCK_EX)
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        with other_path.open('a') as other:
            try:
                fcntl.flock(other,fcntl.LOCK_EX|fcntl.LOCK_NB); other_active=False
                fcntl.flock(other,fcntl.LOCK_UN)
            except BlockingIOError: other_active=True
        available=mem_available(); required=2684354560; admission_profile='single-compiler'; measurement=None
        if other_active:
            # Leave 2.5 GiB reserve after at least 2.2 GiB estimated incremental
            # compiler peak plus headroom. Recently admitted compilers may not
            # have allocated their peak yet, so reserve another 2.5 GiB then.
            required=5368709120; admission_profile='second-compiler-2.5GiB-increment-budget'
            if a.source=='RequestProject/ClosedImmersion/FinitePresentation.lean':
                imports=re.findall(r'^\s*(?:public\s+)?import\s+([^\n]+)',source.read_text(),re.M)
                mp=root/'verification/focused-runs/FinitePresentation-20261002T051038.json'
                if imports==['Mathlib.AlgebraicGeometry.Modules.Tilde','Mathlib.Algebra.Module.FinitePresentation'] and mp.exists():
                    md=json.loads(mp.read_text()); peak=md.get('child_usage',{}).get('peak_rss_bytes',1<<60)
                    if peak<=1342177280 and all(input_hashes.get(k)==md.get('project_import_source_hashes',{}).get(k) for k in ['lean-toolchain','lake-manifest.json','lakefile.toml']):
                        required=4294967296; admission_profile='FinitePresentation-1.5GiB-increment-budget-with-measured-peak'; measurement={'receipt':str(mp.relative_to(root)),'peak_rss_bytes':peak}
            imports=re.findall(r'^\s*(?:public\s+)?import\s+([^\n]+)',source.read_text(),re.M)
            if a.cached_env and a.import_cache and imports==['RequestProject.ClosedImmersion.OpenRestriction']:
                samples=[root/'verification/focused-runs/RestrictionPushforward-20261002T052954.json',root/'verification/focused-runs/RestrictionPushforward-20261002T053813.json']
                if all(x.exists() for x in samples):
                    measured=[json.loads(x.read_text()) for x in samples]
                    peak=max(x.get('child_usage',{}).get('peak_rss_bytes',1<<60) for x in measured)
                    keys=['RequestProject/ClosedImmersion/OpenRestriction.lean','lean-toolchain','lake-manifest.json','lakefile.toml']
                    if peak<=1744830464 and all(input_hashes.get(k)==x.get('project_import_source_hashes',{}).get(k) for x in measured for k in keys):
                        required=4563402752; admission_profile='OpenRestriction-only-1.75GiB-increment-budget-with-measured-peak'
                        measurement={'receipts':[str(x.relative_to(root)) for x in samples],'peak_rss_bytes':peak,'increment_budget_bytes':1879048192,'reserve_bytes':2684354560}
            if a.source in ['RequestProject/ClosedImmersion/GlobalCoherence.lean','RequestProject/ClosedImmersion/SectionModuleComparison.lean']:
                mp=(root/'verification/focused-runs/GlobalCoherence-20261002T061731.json') if source.stem=='GlobalCoherence' else sorted((root/'verification/focused-runs').glob('SectionModuleComparison-*.json'))[-1]
                md=json.loads(mp.read_text()); peak=md.get('child_usage',{}).get('peak_rss_bytes',1<<60)
                required=max(required,6979321856); admission_profile=source.stem+'-4GiB-increment-budget-with-measured-peak'
                measurement={'receipt':str(mp.relative_to(root)),'peak_rss_bytes':peak,'increment_budget_bytes':4294967296,'reserve_bytes':2684354560}
            if a.source.startswith('RequestProject/TwistGeneration/') and any(k.startswith('RequestProject/ProjectiveTwists/') or k=='RequestProject/ClosedImmersion/AffineQuasicoherent.lean' for k in input_hashes):
                mp=root/'verification/focused-runs/ChartMapGluing-20261002T064118.json'
                if mp.exists():
                    md=json.loads(mp.read_text()); peak=md.get('child_usage',{}).get('peak_rss_bytes')
                    required=max(required,7247757312); admission_profile='S3B-heavy-import-4.25GiB-increment-budget'
                    measurement={'receipt':str(mp.relative_to(root)),'peak_rss_bytes':peak,'increment_budget_bytes':4563402752,'reserve_bytes':2684354560,'reason':'conservative budget for same pinned heavy projective/affine dependency families'}
            if 'RequestProject/TwistGeneration/TwistedModule.lean' in input_hashes:
                mp=root/'verification/focused-runs/TwistedModule-20261002T070117.json'
                md=json.loads(mp.read_text()); peak=md.get('child_usage',{}).get('peak_rss_bytes')
                required=max(required,8589934592); admission_profile='actual-twisted-module-5.5GiB-increment-budget'
                measurement={'receipt':str(mp.relative_to(root)),'peak_rss_bytes':peak,'increment_budget_bytes':5905580032,'reserve_bytes':2684354560}
            if root.name == 'vasiu-dev':
                required=max(required,6442450944); admission_profile='Vasiu-3.5GiB-increment-plus-2.5GiB-reserve'
                measurement={'observed_peak_gib':3.125,'increment_budget_bytes':3758096384,'reserve_bytes':2684354560}
            if a.source.startswith('RequestProject/ProjectiveFiniteness/'):
                required=max(required,6979321856); admission_profile='S4-projective-finiteness-4GiB-increment-plus-2.5GiB-reserve'
                measurement={'observed_peak_bytes':3702710272,'increment_budget_bytes':4294967296,'reserve_bytes':2684354560}
            meta=home/('compiler-slot-2.json' if a.slot==1 else 'compiler-slot-1.json')
            try:
                other_meta=json.loads(meta.read_text()); recent=time.time()-other_meta['admitted_unix']<60
                fresh_budget=5905580032 if other_meta.get('source','').startswith('RequestProject/TwistGeneration/') else 4294967296 if other_meta.get('source') in ['RequestProject/ClosedImmersion/GlobalCoherence.lean','RequestProject/ClosedImmersion/SectionModuleComparison.lean'] else 2684354560
                if other_meta.get('root_name') == 'vasiu-dev': fresh_budget=max(fresh_budget,3758096384)
                if other_meta.get('source','').startswith('RequestProject/ProjectiveFiniteness/'): fresh_budget=max(fresh_budget,4294967296)
            except (OSError,KeyError,ValueError): recent=True; fresh_budget=4294967296
            if recent: required+=fresh_budget
        if available<required:
            raise SystemExit(f'No compiler launched: {available} available bytes below {required} admission threshold; retry after existing work drains.')
        (home/f'compiler-slot-{a.slot}.json').write_text(json.dumps({'admitted_unix':time.time(),'root_name':root.name,'source':a.source,'available_bytes':available,'required_bytes':required}))
        fcntl.flock(admission,fcntl.LOCK_UN)
    with log.open('w') as f:
        stage=out/'artifact-staging'/name; stage.mkdir(parents=True,exist_ok=False)
        obj=stage/(source.stem+'.olean'); ilean=stage/(source.stem+'.ilean')
        run_env={**os.environ,'LEAN_NUM_THREADS':'1'}; env_identity=None; import_cache_manifest=None
        prefix=['lake','env','lean']
        if a.cached_env:
            ep=root/'.verification/lean-compiler-env.json'; vp=root/'.verification/lean-env-validation.json'
            ed=json.loads(ep.read_text()); vd=json.loads(vp.read_text())
            assert ed['root']==str(root) and vd['passed']
            assert hashlib.sha256(ep.read_bytes()).hexdigest()==vd['env_capture_sha256']
            assert all(hashlib.sha256((root/k).read_bytes()).hexdigest()==v for k,v in ed['config_hashes'].items())
            exe=Path(ed['lean_executable']); assert hashlib.sha256(exe.read_bytes()).hexdigest()==ed['lean_executable_sha256']
            assert set(ed['env'])=={'LEAN','LEAN_SYSROOT','LEAN_PATH','LEAN_SRC_PATH','LEAN_GITHASH','LD_LIBRARY_PATH','PATH'}
            for k,v in ed['env'].items():
                if v is None: run_env.pop(k,None)
                else: run_env[k]=v
            prefix=[str(exe)]; env_identity=vd['env_capture_sha256']
        if a.import_cache:
            assert a.cached_env, 'Exported cache requires validated pinned compiler environment'
            cache=Path('/tmp/arithmetic-mathlib-exported-8f9d9cff'); mp=cache/'MANIFEST.json'
            mh=hashlib.sha256(mp.read_bytes()).hexdigest(); assert mh=='1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199'
            cm=json.loads(mp.read_text()); assert cm['mathlib_commit']=='8f9d9cff6bd728b17a24e163c9402775d9e6a365' and cm['lean_version']=='4.28.0'
            assert subprocess.check_output(['git','-C',str(root/'.lake/packages/mathlib'),'rev-parse','HEAD'],text=True).strip()==cm['mathlib_commit']
            assert mem_available()>=2684354560 and shutil.disk_usage('/tmp').free>=1610612736
            run_env['LEAN_PATH']=str(cache)+os.pathsep+run_env.get('LEAN_PATH',''); import_cache_manifest=mh
        command=prefix+['-j1','-o',str(obj),'-i',str(ilean),a.source]
        child=subprocess.Popen(command,stdout=f,stderr=subprocess.STDOUT,start_new_session=True,env=run_env)
        interrupted=[None]
        def forward_signal(sig, frame):
            interrupted[0]=sig
            if child.poll() is None:
                try: os.killpg(child.pid,sig)
                except ProcessLookupError: pass
        signal.signal(signal.SIGINT,forward_signal); signal.signal(signal.SIGTERM,forward_signal)
        started=time.time(); data={'module':str(Path(a.source).with_suffix('')).replace('/','.'),'source':a.source,'source_sha256':source_hash,'input_sha256':input_hash,'input_hash_algorithm':'sha256(sorted-json(project-recursive-source-and-toolchain-manifest-hashes))','project_import_source_hashes':input_hashes,'command':command,'pid':child.pid,'log':str(log.relative_to(root)),'started_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'terminal':False,'compiler_slot':a.slot,'cached_lake_env_sha256':env_identity,'exported_cache_manifest_sha256':import_cache_manifest,'admission_profile':admission_profile,'admission_measurement':measurement,'admission_mem_available_bytes':available,'admission_required_bytes':required}
        while child.poll() is None:
            data.update(heartbeat_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),elapsed_seconds=time.time()-started,log_bytes=log.stat().st_size,mem_available_bytes=mem_available(),process_samples=process_metrics(child.pid)); save(data); time.sleep(10)
        code=child.returncode; unchanged=inputs()==input_hashes
        usage=resource.getrusage(resource.RUSAGE_CHILDREN)
        data['child_usage']={'user_seconds':usage.ru_utime,'system_seconds':usage.ru_stime,'peak_rss_bytes':usage.ru_maxrss*1024,'major_faults':usage.ru_majflt,'minor_faults':usage.ru_minflt}
        data.update(exit_code=code,terminal=True,interruption_signal=interrupted[0],source_unchanged=hashlib.sha256(source.read_bytes()).hexdigest()==source_hash,inputs_unchanged=unchanged,elapsed_seconds=time.time()-started,completed_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
        if code==0 and unchanged and obj.exists():
            dest=root/'.lake/build/lib/lean'/Path(a.source).parent; dest.mkdir(parents=True,exist_ok=True)
            hashes={}
            for part in stage.glob(source.stem+'.*'):
                target=dest/part.name; os.replace(part,target); hashes[str(target.relative_to(root))]=hashlib.sha256(target.read_bytes()).hexdigest()
            data['artifact_sha256']=hashes; data['olean_sha256']=hashlib.sha256((dest/obj.name).read_bytes()).hexdigest()
            receipts=out/'receipts'; receipts.mkdir(exist_ok=True)
            target=receipts/(data['module']+'.json'); tmp=target.with_suffix('.tmp'); tmp.write_text(json.dumps(data,indent=2)+'\n'); os.replace(tmp,target)
        save(data)
print(json.dumps(data)); print(log.read_text()); raise SystemExit(code)
