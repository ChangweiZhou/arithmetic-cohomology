from pathlib import Path
import asyncio,json,datetime,hashlib,os
from aristotlelib.project import Project,FollowUpMode
root=Path(__file__).resolve().parents[3]
d=Path(__file__).resolve().parent/'evaluation'
def save(p,v):
 t=p.with_suffix(p.suffix+'.tmp');t.write_text(json.dumps(v,indent=2)+'\n');os.replace(t,p)
async def main():
 receipt=d/'submission.json'
 if receipt.exists():raise RuntimeError('Receipt exists: reconcile; never blindly resubmit')
 r=json.loads((d/'readiness.json').read_text())
 for name,h in r.get('source_sha256',{}).items():
  if hashlib.sha256((root/name).read_bytes()).hexdigest()!=h:raise RuntimeError('Source changed: '+name)
 prompt=(d/'REQUEST.txt').read_text()+'\n\nExact definition-only source (instructions, no attachment):\n```lean\n'+(d/'SourceScalarDefinitions.lean').read_text()+'\n```'
 project_id='03cf0974-f1f0-4701-b809-a2561fb89594'
 project=await Project.from_id(project_id)
 tasks,_=await project.get_tasks(limit=1)
 if tasks and tasks[0].status.name not in {'COMPLETE','COMPLETE_WITH_ERRORS','FAILED','CANCELLED'}:raise RuntimeError('Existing project not terminal: '+tasks[0].status.name)
 record=dict(project_id=project_id,state='submitting',started_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),prompt_sha256=hashlib.sha256(prompt.encode()).hexdigest(),previous_task_id=tasks[0].agent_task_id if tasks else None,files=[],delivery_mode='instruction-only formal scalar proof',requires_local_formalization=False)
 save(receipt,record)
 try:
  task=await project.ask(prompt,mode=FollowUpMode.INSTRUCT,files=None)
  record.update(state='accepted',task_id=task.agent_task_id,remote_status=task.status.name,accepted_at=datetime.datetime.now(datetime.timezone.utc).isoformat())
  save(receipt,record);print(json.dumps(record))
 except Exception as e:
  record.update(state='unknown_outcome',error=f'{type(e).__name__}: {e}');save(receipt,record);raise
asyncio.run(main())
