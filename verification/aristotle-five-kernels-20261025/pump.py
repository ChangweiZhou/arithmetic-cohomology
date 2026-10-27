"""One bounded pass: snapshot accepted tasks, retrieve terminal exports, submit at most one pending kernel.
No source uploads, cancellation, source execution, extraction, or Lean compilation.
Unknown submission outcomes require manual reconciliation before retrying.
"""
from pathlib import Path
import asyncio,datetime,json,hashlib,os
from aristotlelib.project import Project
from aristotlelib.api_request import AristotleAPIError
ROOT=Path(__file__).resolve().parent
ACTIVE={'QUEUED','IN_PROGRESS','UNKNOWN'}
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def save(path,obj):
    temp=path.with_suffix(path.suffix+'.tmp');temp.write_text(json.dumps(obj,indent=2)+'\n');os.replace(temp,path)
def read(path):return json.loads(path.read_text())
async def main():
    lock=ROOT/'pump.lock'
    try:fd=os.open(lock,os.O_CREAT|os.O_EXCL|os.O_WRONLY)
    except FileExistsError:raise SystemExit('Pump lock exists; inspect live process before removing')
    os.write(fd,str(os.getpid()).encode());os.close(fd)
    try:
        records=[];blocked=False;events=[]
        for n in range(1,6):
            d=ROOT/f'K{n}';path=d/'submission.json'
            r=read(path) if path.exists() else {'kernel':f'K{n}','state':'prepared_not_submitted','files':[]}
            if r.get('project_id'):
                p=await Project.from_id(r['project_id']);tasks,_=await p.get_tasks(limit=1)
                if not tasks:blocked=True;events.append(f'K{n}: accepted project has no visible task')
                else:
                    t=tasks[0];previous=r.get('remote_status')
                    r.update(task_id=t.agent_task_id,remote_status=t.status.name,observed_at=now(),output_summary=t.output_summary)
                    if previous!=t.status.name:events.append(f'K{n}: {previous} -> {t.status.name}')
                    if t.status.name in ACTIVE:blocked=True
                    elif not r.get('retrieval'):
                        if p.has_files:
                            dest=d/'result.tar.gz';await p.get_files(destination=dest)
                            r['retrieval']={'path':str(dest.relative_to(ROOT)),'sha256':hashlib.sha256(dest.read_bytes()).hexdigest(),'retrieved_at':now(),'review_status':'unreviewed_do_not_execute'}
                            events.append(f'K{n}: terminal export retrieved; local review and verification required')
                        else:
                            r['retrieval']={'state':'terminal_without_export','observed_at':now()}
                            events.append(f'K{n}: terminal without source export; inspect summary')
                save(path,r)
            elif r.get('state') in {'submitting','unknown_outcome','failed_or_unknown'}:
                # HTTP429 explicit capacity refusal did not accept a task.
                if 'too many projects' in r.get('error',''):
                    r['state']='capacity_refused_not_submitted';save(path,r)
                else:blocked=True;events.append(f'K{n}: unresolved submission outcome, no blind retry')
            records.append(r)
        if not blocked:
            for n,r in enumerate(records,1):
                if r.get('project_id'):continue
                if r.get('state') not in {'prepared_not_submitted','capacity_refused_not_submitted'}:break
                d=ROOT/f'K{n}';path=d/'submission.json'
                last=r.get('attempted_at') or r.get('started_at')
                if last and (datetime.datetime.now(datetime.timezone.utc)-datetime.datetime.fromisoformat(last)).total_seconds()<120:break
                prompt=(d/'ASSIGNMENT.txt').read_text()
                history=r.get('attempt_history',[])
                if path.exists():history.append({k:v for k,v in r.items() if k!='attempt_history'})
                r={'kernel':f'K{n}','state':'submitting','attempted_at':now(),'prompt_sha256':hashlib.sha256(prompt.encode()).hexdigest(),'files':[],'attempt_history':history}
                records[n-1]=r;save(path,r)
                try:
                    p=await Project.create(prompt=prompt)
                    r.update(state='submitted',project_id=p.project_id,delivery_confirmed=True)
                    events.append(f'K{n}: submitted {p.project_id}')
                except AristotleAPIError as e:
                    r.update(state='capacity_refused_not_submitted' if 'too many projects' in str(e) else 'unknown_outcome',error=str(e))
                    events.append(f'K{n}: {r["state"]}: {e}')
                finally:save(path,r)
                break
        batch=read(ROOT/'batch.json')
        batch.update(observed_at=now(),submissions=records,submitted_count=sum(bool(r.get('project_id')) for r in records),terminal_count=sum(r.get('remote_status') not in ACTIVE and bool(r.get('remote_status')) for r in records),state='active_or_capacity_queued',last_events=events)
        save(ROOT/'batch.json',batch)
        print(json.dumps({'submitted':batch['submitted_count'],'terminal':batch['terminal_count'],'events':events}))
    finally:lock.unlink(missing_ok=True)
asyncio.run(main())
