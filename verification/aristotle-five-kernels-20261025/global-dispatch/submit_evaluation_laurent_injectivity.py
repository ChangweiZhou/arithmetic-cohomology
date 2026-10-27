"""Single same-project math-only request; unknown outcomes require reconciliation."""
from pathlib import Path
import asyncio, datetime, hashlib, json, os
from aristotlelib.project import Project, FollowUpMode
BASE=Path(__file__).resolve().parent
D=BASE/'evaluation-laurent-injectivity'
PREV=BASE/'formal-contraction-global'/'correction'
def save(p,v):
 t=p.with_suffix(p.suffix+'.tmp');t.write_text(json.dumps(v,indent=2)+'\n');os.replace(t,p)
async def main():
 receipt=D/'submission.json'
 if receipt.exists():
  print('Existing intent/receipt: reconcile, no duplicate');return
 manifest=json.loads((BASE/'coordination.json').read_text())
 assert not manifest.get('remote_active'), 'Existing active task; no dispatch'
 prior=json.loads((PREV/'submission.json').read_text())
 review=json.loads((PREV/'local-review.json').read_text())
 assert prior.get('retrieval') and review['status']=='passed-pinned4.32-commutative-algebra-only'
 prompt=(D/'assignment.txt').read_text()
 assert len(prompt)<8000 and all(x not in prompt for x in ['/Users/','```','import Mathlib','TRANSPARENT SOURCE SNAPSHOT'])
 project=await Project.from_id(prior['project_id'])
 tasks,_=await project.get_tasks(limit=1)
 assert tasks and tasks[0].agent_task_id==prior['task_id'], 'Latest-task mismatch; reconcile'
 assert tasks[0].status.name in {'COMPLETE','COMPLETE_WITH_ERRORS','FAILED','CANCELLED'}
 now=datetime.datetime.now(datetime.timezone.utc).isoformat()
 record={'state':'submitting','observed_at':now,'project_id':prior['project_id'],'previous_task_id':prior['task_id'],'payload':'mathematical instructions only','files':[],'prompt_characters':len(prompt),'prompt_sha256':hashlib.sha256(prompt.encode()).hexdigest(),'requires_local_formalization':True}
 save(receipt,record)
 manifest['remote_dispatch_intent']=record.copy();save(BASE/'coordination.json',manifest)
 try:
  task=await project.ask(prompt,mode=FollowUpMode.INSTRUCT,files=None)
  record.update(state='accepted',task_id=task.agent_task_id,remote_status=task.status.name,accepted_at=datetime.datetime.now(datetime.timezone.utc).isoformat())
  save(receipt,record)
  manifest=json.loads((BASE/'coordination.json').read_text())
  manifest['active_submission']=record.copy();manifest['remote_active']=[record.copy()];manifest['remote_dispatch_intent']=None
  manifest.setdefault('remote_dispatch_history',[]).append(record.copy());save(BASE/'coordination.json',manifest)
  print(json.dumps(record))
 except Exception as error:
  record.update(state='unknown_outcome',error=f'{type(error).__name__}: {error}');save(receipt,record);raise
asyncio.run(main())
