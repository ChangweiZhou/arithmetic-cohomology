"""One reviewed, instruction-only follow-up. Never retries an existing intent."""
from pathlib import Path
import asyncio, datetime, hashlib, json, os
from aristotlelib.project import Project, FollowUpMode
ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent

def save(p,d):
 p.parent.mkdir(parents=True,exist_ok=True)
 t=p.with_suffix(p.suffix+'.tmp');t.write_text(json.dumps(d,indent=2)+'\n');os.replace(t,p)

async def main():
 manifest=json.loads((BASE/'coordination.json').read_text())
 assert not manifest.get('remote_active'), 'Active remote task: wait; do not duplicate'
 prior=manifest['active_submission']
 assert prior.get('retrieval') and prior.get('dispatch_review_complete'), 'Review prior terminal export first'
 queue=json.loads((ROOT/'queue.json').read_text())
 usable={e['id'] for e in queue['tasks'] if e.get('state')=='terminal-reviewed' and e.get('review_outcome')=='usable'}
 usable.update(k for k,v in queue.get('component_reviews',{}).items() if v.get('state')=='terminal-reviewed' and v.get('review_outcome')=='usable')
 entry=next((e for e in queue['tasks'] if e['state']=='root-reviewed-ready' and all(d in usable for d in e.get('depends_on',[]))),None)
 if not entry: print('No ready task');return
 dest=ROOT/'tasks'/entry['id'];receipt=dest/'submission.json'
 if receipt.exists(): raise RuntimeError('Existing intent/receipt: reconcile; no retry')
 prompt=(ROOT/entry['prompt']).read_text()
 assert hashlib.sha256(prompt.encode()).hexdigest()==entry['prompt_sha256']
 assert entry['id']=='indeterminacy-quotient-critical-comparison'
 provenance=json.loads((ROOT/entry['source_provenance']).read_text())
 assert provenance['prompt_sha256']==entry['prompt_sha256'] and provenance['prompt_characters']==len(prompt)
 assert len(prompt)<240000 and not any(s in prompt for s in ['/Users/','```','import Mathlib','TRANSPARENT SOURCE SNAPSHOT'])
 project=await Project.from_id(prior['project_id'])
 tasks,_=await project.get_tasks(limit=1,newest_first=True)
 assert tasks and tasks[0].agent_task_id==prior['task_id'], 'Latest-task mismatch: reconcile'
 assert tasks[0].status.name in {'COMPLETE','COMPLETE_WITH_ERRORS','FAILED','CANCELLED'}
 record={'state':'submitting','observed_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'project_id':prior['project_id'],'previous_task_id':prior['task_id'],'queue_key':entry['id'],'receipt_path':str(receipt.relative_to(BASE)),'payload':'reviewed public IUTII/III definitions and mathematical corrections only; no private code/files','files':[],'prompt_characters':len(prompt),'prompt_sha256':entry['prompt_sha256'],'requires_local_formalization':True}
 save(receipt,record)
 manifest['remote_dispatch_intent']=record.copy();save(BASE/'coordination.json',manifest)
 entry['state']='submission-intent-recorded';save(ROOT/'queue.json',queue)
 try:
  task=await project.ask(prompt,mode=FollowUpMode.INSTRUCT,files=None)
 except Exception as err:
  record.update(state='unknown_outcome',error=f'{type(err).__name__}: {err}');save(receipt,record);raise
 record.update(state='accepted',task_id=task.agent_task_id,remote_status=task.status.name,accepted_at=datetime.datetime.now(datetime.timezone.utc).isoformat())
 save(receipt,record)
 manifest=json.loads((BASE/'coordination.json').read_text());manifest['active_submission']=record.copy();manifest['remote_active']=[record.copy()];manifest['remote_dispatch_intent']=None;manifest.setdefault('remote_dispatch_history',[]).append(record.copy());save(BASE/'coordination.json',manifest)
 entry['state']='accepted';entry['task_id']=task.agent_task_id;save(ROOT/'queue.json',queue)
 print(json.dumps(record))

asyncio.run(main())
