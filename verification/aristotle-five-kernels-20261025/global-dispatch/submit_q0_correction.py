from pathlib import Path
import asyncio,json,datetime,hashlib,os
from aristotlelib.project import Project,FollowUpMode
root=Path(__file__).resolve().parents[3]
d=Path(__file__).resolve().parent/'quotient-model-plan'/'Q0-source-factorization'/'correction'
def save(p,v):
 t=p.with_suffix(p.suffix+'.tmp');t.write_text(json.dumps(v,indent=2)+'\n');os.replace(t,p)
async def main():
 receipt=d/'submission.json'
 if receipt.exists():raise RuntimeError('Receipt exists: reconcile; never blindly resubmit')
 r=json.loads((d/'readiness.json').read_text())
 for name,h in r['source_sha256'].items():
  if hashlib.sha256((root/name).read_bytes()).hexdigest()!=h:raise RuntimeError('Source changed: '+name)
 prompt=(d/'ASSIGNMENT.txt').read_text()+'\n\nLocal paths identify provenance only; you cannot read this repository. Use the explicit category and original presentation definitions given here, and identify any insufficient datum rather than assume it.'
 project_id='02e4eeaa-7000-4399-912b-0d060214d4b2'
 project=await Project.from_id(project_id)
 tasks,_=await project.get_tasks(limit=1)
 if tasks and tasks[0].status.name not in {'COMPLETE','COMPLETE_WITH_ERRORS','FAILED','CANCELLED'}:raise RuntimeError('Existing project not terminal: '+tasks[0].status.name)
 record=dict(project_id=project_id,state='submitting',started_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),prompt_sha256=hashlib.sha256(prompt.encode()).hexdigest(),previous_task_id=tasks[0].agent_task_id if tasks else None,files=[],delivery_mode=r['delivery_mode'],requires_local_formalization=True)
 save(receipt,record)
 try:
  task=await project.ask(prompt,mode=FollowUpMode.INSTRUCT,files=None)
  record.update(state='accepted',task_id=task.agent_task_id,remote_status=task.status.name,accepted_at=datetime.datetime.now(datetime.timezone.utc).isoformat())
  save(receipt,record);print(json.dumps(record))
 except Exception as e:
  record.update(state='unknown_outcome',error=f'{type(e).__name__}: {e}');save(receipt,record);raise
asyncio.run(main())
