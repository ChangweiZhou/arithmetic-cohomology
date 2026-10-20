"""Submit the user-authorized Stage 1 continuation once through Aristotle CLI."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import subprocess

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
FOLDER = ROOT / 'handoffs/Aristotle-Stage1-20261020'
project_id = '0bbbb861-29d6-44c4-9e44-475a30eb8618'
receipt = HERE / 'submission.json'
if receipt.exists():
    raise SystemExit('An existing submission attempt is recorded. Check the remote tasks before retrying.')
files = sorted(p for p in FOLDER.iterdir() if p.is_file())
prompt = (FOLDER / 'STAGE1_ASSIGNMENT.txt').read_text()
state = {'project_id': project_id, 'previous_task_id': '89b39493-80e8-463e-a50b-c44bacf598b9',
         'started_at': datetime.now(timezone.utc).isoformat(), 'state': 'submitting',
         'command': 'aristotle continue EXISTING_PROJECT PROMPT --mode instruct --files [80 individual files]',
         'prompt_sha256': hashlib.sha256(prompt.encode()).hexdigest(),
         'files': [{'name': p.name, 'sha256': hashlib.sha256(p.read_bytes()).hexdigest(),
                    'bytes': p.stat().st_size} for p in files]}
receipt.write_text(json.dumps(state, indent=2) + '\n')
result = subprocess.run(['aristotle', 'continue', project_id, prompt, '--mode', 'instruct',
                         '--files', *map(str, files)], capture_output=True, text=True)
(HERE / 'cli-response.txt').write_text(result.stdout + result.stderr)
state.update(state='submitted' if result.returncode == 0 else 'submission_failed_or_unknown',
             cli_exit_code=result.returncode, finished_at=datetime.now(timezone.utc).isoformat())
receipt.write_text(json.dumps(state, indent=2) + '\n')
print('CLI exit:', result.returncode)
print('Files:', len(files), '; bytes:', sum(p.stat().st_size for p in files))
print((result.stdout + result.stderr)[-1800:])
raise SystemExit(result.returncode)
