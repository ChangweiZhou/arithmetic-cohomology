from pathlib import Path
import json,asyncio,datetime
from aristotlelib.project import Project
root=Path(__file__).resolve().parent
async def main():
    records=[]
    for n in range(1,6):
        d=root/f'K{n}'; r=d/'submission.json'
        if not r.exists():
            records.append({'kernel':f'K{n}','state':'prepared_not_submitted'})
            continue
        rec=json.loads(r.read_text())
        if not rec.get('project_id'):
            rec['state']='capacity_refused_not_submitted' if 'too many projects' in rec.get('error','') else rec['state']
            records.append(rec);continue
        p=await Project.from_id(rec['project_id'])
        tasks,_=await p.get_tasks(limit=1)
        if tasks:
            t=tasks[0]
            rec.update(task_id=t.agent_task_id,remote_status=t.status.name,output_summary=t.output_summary,observed_at=datetime.datetime.now(datetime.timezone.utc).isoformat())
            r.write_text(json.dumps(rec,indent=2)+'\n')
            print(f'K{n}: {t.status.name} {t.agent_task_id}',flush=True)
            if t.output_summary:print(t.output_summary[-4500:],flush=True)
        records.append(rec)
    batch=json.loads((root/'batch.json').read_text())
    batch.update(state='partially_submitted_capacity_limited',submissions=records)
    (root/'batch.json').write_text(json.dumps(batch,indent=2)+'\n')
asyncio.run(main())
