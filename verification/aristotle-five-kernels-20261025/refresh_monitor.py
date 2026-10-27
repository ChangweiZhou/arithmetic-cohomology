"""Refresh only this batch's monitor fields, preserving other state/history."""
from pathlib import Path
import json,datetime,os
ROOT=Path(__file__).resolve().parents[2]
BATCH=Path(__file__).resolve().parent
MONITOR=ROOT/'verification/source-faithful-restart/monitor'
def read(p):return json.loads(p.read_text())
def save(p,d):
 t=p.with_suffix(p.suffix+'.tmp');t.write_text(json.dumps(d,indent=2)+'\n');os.replace(t,p)
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
b=read(BATCH/'batch.json');reviews={}
for n in range(1,6):
 p=BATCH/f'K{n}'/'review.json'
 if p.exists():reviews[f'K{n}']=read(p)
b.update(local_review_updated_at=now,local_reviews=reviews)
if b.get('terminal_count')==5:b['state']='remote_complete_local_verification_in_progress'
save(BATCH/'batch.json',b)
q=read(MONITOR/'compiler-queue.json')
for name in ['worker-health.json','current-progress.json']:
 p=MONITOR/name;d=read(p);s=d.get('aristotle_kernel_batch',{})
 s.update(observed_at=now,submitted_count=b.get('submitted_count'),terminal_count=b.get('terminal_count'),pending=[r['kernel'] for r in b.get('submissions',[]) if not r.get('project_id')],remote_active=[r['kernel'] for r in b.get('submissions',[]) if r.get('remote_status') in ['QUEUED','IN_PROGRESS']],local_reviews=reviews,current_compiler_grant=q.get('current_grant'),canonical_E_proved=False,hJoint_proved=False)
 s.pop('local_verification',None);d['aristotle_kernel_batch']=s;save(p,d)
print('Refreshed scoped batch and monitor observations.')
# Runtime visibility is provided by the root's actual collaboration snapshot,
# never inferred from compiler silence or source status alone.
runtime_path=BATCH/'worker-runtime-snapshot.json'
if runtime_path.exists():
 rt=read(runtime_path)
 mapping={'hull-quotient':'gate_a_geometry','shifts-she':'gate_a_actions','volume-comparison':'gate_a_evaluation','descent-ipl':'root'}
 health=read(MONITOR/'worker-health.json');progress=read(MONITOR/'current-progress.json')
 for ident,agent in mapping.items():
  state=rt['agents'].get(agent)
  if not state:continue
  status_path=ROOT/'verification/source-faithful-restart/workers'/ident/'status.json'
  status=read(status_path) if status_path.exists() else {}
  row=health.setdefault('workers',{}).setdefault(ident,{})
  row.update(agent='/root' if agent=='root' else '/root/'+agent,runtime_state=state,checked_at=rt['observed_at'],reason='Actual collaboration runtime; completed means bounded turn finished, not Gate A proof closure')
  for entry in progress.get('workers',[]):
   if entry.get('id')==ident:
    entry.update(agent=row['agent'],runtime_state=state,runtime_checked_at=rt['observed_at'])
    for key in ['phase','summary','remaining']:
     if key in status:entry[key]=status[key]
    if ident=='descent-ipl':
     dispatch=read(BATCH/'global-dispatch/coordination.json')
     observed=dispatch.get('latest_runtime_observation',{})
     entry.update(phase='Coordinating original assembly and one compiler',summary=observed.get('root','Reviewing original integrations and the live compiler queue')+'; canonical E and SAME-E hJoint remain open.',runtime_checked_at=rt['observed_at'])
 save(MONITOR/'worker-health.json',health);save(MONITOR/'current-progress.json',progress)
