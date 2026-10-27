from pathlib import Path
import asyncio,json,datetime,hashlib,os
from aristotlelib.project import Project
D=Path(__file__).resolve().parent/'quotient-model-plan'/'Q0-source-factorization'/'correction'
def save(p,v):
 t=p.with_suffix(p.suffix+'.tmp');t.write_text(json.dumps(v,indent=2)+'\n');os.replace(t,p)
async def main():
 path=D/'submission.json';r=json.loads(path.read_text())
 if r.get('retrieval'):print('Already retrieved; no terminal repoll');return
 p=await Project.from_id(r['project_id']);tasks,_=await p.get_tasks(limit=1)
 if not tasks or tasks[0].agent_task_id!=r['task_id']:raise RuntimeError('Task mismatch; reconcile before any change')
 t=tasks[0];r.update(remote_status=t.status.name,observed_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),output_summary=t.output_summary)
 if t.status.name in {'COMPLETE','COMPLETE_WITH_ERRORS','FAILED','CANCELLED'}:
  if p.has_files:
   dest=D/'result.tar.gz';await p.get_files(destination=dest)
   r['retrieval']=dict(path=str(dest),sha256=hashlib.sha256(dest.read_bytes()).hexdigest(),review_status='unreviewed_do_not_execute')
  else:r['retrieval']=dict(state='terminal_without_export')
 save(path,r);print(json.dumps(r))
asyncio.run(main())
