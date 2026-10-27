"""Submit five standalone prompts with the installed SDK; no files uploaded.
Uses SDK directly because CLI submit incorrectly stats long prompts as paths.
"""
from pathlib import Path
import asyncio,json,datetime,hashlib
from aristotlelib.project import Project
root=Path(__file__).resolve().parent
async def main():
    for n in range(1,6):
        d=root/f'K{n}'; receipt=d/'submission.json'
        if receipt.exists():
            print(f'K{n}: existing receipt; no duplicate submission',flush=True)
            continue
        prompt=(d/'ASSIGNMENT.txt').read_text()
        record={'kernel':f'K{n}','state':'submitting','started_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'prompt_sha256':hashlib.sha256(prompt.encode()).hexdigest(),'files':[],'scope':'Standalone mathematical instructions only; no repository files attached'}
        receipt.write_text(json.dumps(record,indent=2)+'\n')
        try:
            project=await Project.create(prompt=prompt)
            record.update(state='submitted',project_id=project.project_id,delivery_confirmed=True)
            receipt.write_text(json.dumps(record,indent=2)+'\n')
            print(f'K{n}: submitted {project.project_id}',flush=True)
        except Exception as e:
            record.update(state='unknown_outcome',error=f'{type(e).__name__}: {e}')
            receipt.write_text(json.dumps(record,indent=2)+'\n')
            print(f'K{n}: unknown outcome; reconcile before retry',flush=True)
            raise
    records=[json.loads((root/f'K{n}'/'submission.json').read_text()) for n in range(1,6)]
    batch=json.loads((root/'batch.json').read_text())
    batch['state']='submitted' if all(r.get('delivery_confirmed') for r in records) else 'partial_or_unknown'
    batch['submissions']=records
    (root/'batch.json').write_text(json.dumps(batch,indent=2)+'\n')
asyncio.run(main())
