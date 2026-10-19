from pathlib import Path
import subprocess,os,sys
root=Path.cwd();own=root/'verification/source-faithful-restart/workers/shifts-she'
module=sys.argv[1];assert module.startswith('ActualOriginalBadPlaceCompatibility')
env=dict(os.environ,LEAN_NUM_THREADS='2',XDG_CACHE_HOME=str(root/'.cache-home'),LEAN_PATH=':'.join(map(str,[own,own.parent/'hull-quotient',own.parent/'descent-ipl',own.parent/'volume-comparison',own.parents[1]])))
p=own/(module+'.lean');a=['lake','env','lean','--root='+str(own),'-DrelaxedAutoImplicit=false','-Dwarn.sorry=true',str(p)]
if '--export' in sys.argv:a+=['-o',str(p.with_suffix('.olean'))]
with p.with_suffix('.log').open('w') as f:r=subprocess.run(a,env=env,stdout=f,stderr=subprocess.STDOUT)
print('exit '+str(r.returncode),flush=True)
if r.returncode:print(p.with_suffix('.log').read_text(),flush=True)
sys.exit(r.returncode)
