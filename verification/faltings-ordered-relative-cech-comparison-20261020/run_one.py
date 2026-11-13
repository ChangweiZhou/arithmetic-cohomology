from pathlib import Path
import hashlib,json,os,resource,subprocess,sys,time
root=Path(__file__).resolve().parent
name=sys.argv[1]
assert name in ['FaltingsRelativeCechComplexCompatibility','FaltingsRelativeConcentratedTermsCompatibility','FaltingsOrderedRelativeCechComparison','FaltingsOrderedRelativeCechComparisonAudit','FaltingsOrderedRelativeCechBaseNaturality','FaltingsOrderedRelativeCechOrderedSpecialization','FaltingsComplexFibreCanonicalOpenSys','FaltingsRelativeRectangleOpenSys','FaltingsRelativeCechInfrastructureAudit','FaltingsOrderedRelativeCechBaseNaturalityAudit','FaltingsOrderedRelativeCechOrderedSpecializationAudit']
attempt=sys.argv[2];out=root/'logs'/attempt;out.mkdir(parents=True,exist_ok=False)
env=dict(os.environ);env.update(json.loads((root/'compile-environment.json').read_text()))
source=root/'source'/(name+'.lean');artifact=root/'build'/(name+'.olean')
cmd=['/usr/bin/timeout','--foreground','180',str(Path(env['PATH'].split(':')[0])/'lean'),'-j1','-M6500','-DmaxHeartbeats=200000','-DsynthInstance.maxHeartbeats=20000','-DmaxErrors=5','-o',str(artifact),source.name]
assert os.statvfs(root).f_bavail*os.statvfs(root).f_frsize>=5*1024**3
resource.setrlimit(resource.RLIMIT_FSIZE,(4*1024**2,4*1024**2))
t=time.monotonic()
with (out/'compiler.log').open('w') as log:
 p=subprocess.run(cmd,cwd=root/'source',env=env,stdout=log,stderr=subprocess.STDOUT)
r={'command':cmd,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'exit_code':p.returncode,'seconds':round(time.monotonic()-t,3),'artifact':str(artifact) if artifact.exists() else None,'artifact_sha256':hashlib.sha256(artifact.read_bytes()).hexdigest() if artifact.exists() else None,'peak_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'log':str(out/'compiler.log'),'published':False}
(out/'receipt.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2));print((out/'compiler.log').read_text() if (out/'compiler.log').stat().st_size < 30000 else 'Full compiler output retained in '+str(out/'compiler.log'));sys.exit(p.returncode)
