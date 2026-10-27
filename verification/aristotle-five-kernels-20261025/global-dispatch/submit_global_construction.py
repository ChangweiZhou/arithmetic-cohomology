"""One bounded dispatch of reviewed mathematical instructions, no source payloads."""
from pathlib import Path
import asyncio, datetime, hashlib, json, os
from aristotlelib.project import Project, FollowUpMode

BASE = Path(__file__).resolve().parent
D = BASE / 'global-construction-submission'
PREV = BASE / 'quotient-model-plan' / 'Q0-source-factorization' / 'correction' / 'submission.json'

def save(path, value):
    temp = path.with_suffix(path.suffix + '.tmp')
    temp.write_text(json.dumps(value, indent=2) + '\n')
    os.replace(temp, path)

async def main():
    receipt = D / 'submission.json'
    if receipt.exists():
        print('Existing intent/receipt; reconcile before any retry')
        return
    prompt = (D / 'ASSIGNMENT.txt').read_text()
    assert len(prompt) < 16000
    assert all(s not in prompt for s in ['/Users/', 'TRANSPARENT SOURCE SNAPSHOT', '```', 'import Mathlib'])
    previous = json.loads(PREV.read_text())
    project = await Project.from_id(previous['project_id'])
    tasks, _ = await project.get_tasks(limit=1)
    if not tasks or tasks[0].agent_task_id != previous['task_id']:
        raise RuntimeError('Unexpected task; reconcile before submission')
    task = tasks[0]
    record = dict(observed_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                  previous_task_id=task.agent_task_id, previous_status=task.status.name,
                  state='queued_local_not_submitted', payload='mathematical instructions only',
                  prompt_characters=len(prompt), files=[])
    if task.status.name not in {'COMPLETE', 'COMPLETE_WITH_ERRORS', 'FAILED', 'CANCELLED'}:
        record['reason'] = 'Current Q0 correction active; no interruption'
        save(D / 'queue.json', record)
        print(json.dumps(record))
        return
    if not previous.get('retrieval'):
        record['reason'] = 'Preserve and review previous terminal export before follow-up'
        save(D / 'queue.json', record)
        print(json.dumps(record))
        return
    record.update(state='submitting', project_id=previous['project_id'],
                  prompt_sha256=hashlib.sha256(prompt.encode()).hexdigest(),
                  requires_local_formalization=True)
    save(receipt, record)
    try:
        task = await project.ask(prompt, mode=FollowUpMode.INSTRUCT, files=None)
        record.update(state='accepted', task_id=task.agent_task_id,
                      remote_status=task.status.name,
                      accepted_at=datetime.datetime.now(datetime.timezone.utc).isoformat())
        save(receipt, record)
        save(D / 'queue.json', record)
        print(json.dumps(record))
    except Exception as error:
        record.update(state='unknown_outcome', error=f'{type(error).__name__}: {error}')
        save(receipt, record)
        raise

asyncio.run(main())
