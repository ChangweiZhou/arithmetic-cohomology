"""Check only the manifest's genuinely active queue task; download once."""
from pathlib import Path
import asyncio,datetime,hashlib,json,os
from aristotlelib.project import Project
ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent

def save(p,d):
 t=p.with_suffix(p.suffix+'.tmp');t.write_text(json.dumps(d,indent=2)+'\n');os.replace(t,p)

async def main():
 manifest=json.loads((BASE/'coordination.json').read_text())
 if not manifest.get('remote_active'): print('No active remote task');return
 active=manifest['active_submission']
 assert active.get('queue_key') and active.get('receipt_path'), 'Use original saved checker for pre-queue task'
 path=BASE/active['receipt_path']
 assert path.resolve().is_relative_to(ROOT.resolve())
 r=json.loads(path.read_text())
 if r.get('retrieval'): print('Already retrieved; no terminal repoll');return
 p=await Project.from_id(r['project_id']);tasks,_=await p.get_tasks(limit=1,newest_first=True)
 assert tasks and tasks[0].agent_task_id==r['task_id'], 'Task mismatch: reconcile'
 task=tasks[0];r.update(remote_status=task.status.name,observed_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),output_summary=task.output_summary)
 if task.status.name in {'COMPLETE','COMPLETE_WITH_ERRORS','FAILED','CANCELLED'}:
  if p.has_files:
   dest=path.parent/'result.tar.gz';await p.get_files(destination=dest)
   r['retrieval']={'path':str(dest),'sha256':hashlib.sha256(dest.read_bytes()).hexdigest(),'review_status':'unreviewed_do_not_execute'}
  else:r['retrieval']={'state':'terminal_without_export'}
 save(path,r)
 manifest=json.loads((BASE/'coordination.json').read_text());manifest['active_submission']=r.copy();manifest['remote_active']=[] if r.get('retrieval') else [r.copy()];save(BASE/'coordination.json',manifest)
 print(json.dumps(r))

asyncio.run(main())
