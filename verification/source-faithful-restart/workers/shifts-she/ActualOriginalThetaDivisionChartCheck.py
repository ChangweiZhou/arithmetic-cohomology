from pathlib import Path
from datetime import datetime,timezone
import os,sys,subprocess,time,json,hashlib
root=Path.cwd();own=root/'verification/source-faithful-restart/workers/shifts-she'
name=sys.argv[1];src=own/(name+'.lean');log=own/(name+'.log')
env=dict(os.environ,LEAN_NUM_THREADS='1',XDG_CACHE_HOME=str(root/'.cache-home'),LEAN_PATH=':'.join(map(str,[own,own.parent/'hull-quotient',own.parent/'descent-ipl',own.parent/'volume-comparison',own.parents[1]])))
record={'started_at':datetime.now(timezone.utc).isoformat(),'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest()};start=time.monotonic()
with log.open('w') as out:r=subprocess.run(['lake','env','lean','--root='+str(own),'-DElab.async=false','-Dwarn.sorry=true','-o',str(src.with_suffix('.olean')),str(src)],env=env,stdout=out,stderr=subprocess.STDOUT)
record.update(exit_code=r.returncode,elapsed_seconds=time.monotonic()-start,finished_at=datetime.now(timezone.utc).isoformat(),log_sha256=hashlib.sha256(log.read_bytes()).hexdigest())
p=own/(name+'Attempts.json');old=json.loads(p.read_text()) if p.exists() else {'attempts':[]};old['attempts'].append(record);p.write_text(json.dumps(old,indent=2)+'\n')
print(json.dumps(record),flush=True);print(log.read_text(),flush=True);sys.exit(r.returncode)
