from pathlib import Path
import subprocess,os,sys,hashlib,json
root=Path.cwd();own=root/'verification/source-faithful-restart/workers/shifts-she';overlay=own/'quotient-source-overlay';lib=own/'quotient-overlay-lib';module=sys.argv[1]
assert module in ['Iut.Anabelian.Genuine.QuotientTransport','Iut.Anabelian.Genuine.Theory','ActualOriginalThetaConstantCoverOverlaySpecialization','ActualOriginalThetaConstantCoverOverlayAudit']
plan=json.loads((own/'ActualOriginalThetaConstantCoverOverlayPlan.json').read_text());prod=root/'Iut/Anabelian/Genuine/Theory.lean';assert hashlib.sha256(prod.read_bytes()).hexdigest()==plan['original_Theory_sha256']
p=overlay/Path(module.replace('.','/')).with_suffix('.lean');env=dict(os.environ,LEAN_NUM_THREADS='2',XDG_CACHE_HOME=str(root/'.cache-home'))
basepath=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],env=env,text=True).strip()
leanbin=subprocess.check_output(['lake','env','which','lean'],env=env,text=True).strip()
env['LEAN_PATH']=':'.join([str(lib),str(own),basepath])
a=[leanbin,'--root='+str(overlay),'-DElab.async=false','-Dwarn.sorry=true',str(p)]
if '--export' in sys.argv:
    out=lib/Path(module.replace('.','/')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True);a+=['-o',str(out)]
with p.with_suffix('.log').open('w')as f:r=subprocess.run(a,env=env,stdout=f,stderr=subprocess.STDOUT)
assert hashlib.sha256(prod.read_bytes()).hexdigest()==plan['original_Theory_sha256']
print(module+' exit '+str(r.returncode),flush=True)
if r.returncode:print(p.with_suffix('.log').read_text(),flush=True)
sys.exit(r.returncode)
