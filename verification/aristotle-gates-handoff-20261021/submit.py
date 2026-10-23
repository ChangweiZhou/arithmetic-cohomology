from pathlib import Path
import json,subprocess,hashlib,datetime
h=Path(__file__).resolve().parent;r=h/'submission.json'
if r.exists():raise SystemExit('Existing attempt recorded: inspect remote tasks before retrying')
files=[h/n for n in ['SOURCE_TEXT.json','RESTORE_CURRENT.py','ASSIGNMENT.txt']]
s={'project_id':'0bbbb861-29d6-44c4-9e44-475a30eb8618','base_commit':'c6edc5b97db5752afc0433b4fb89bbbddeef3284','state':'submitting','started_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'files':[{'name':p.name,'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in files]}
r.write_text(json.dumps(s,indent=2)+'\n')
p=subprocess.run(['aristotle','continue',s['project_id'],(h/'ASSIGNMENT.txt').read_text(),'--mode','instruct','--files',*map(str,files)],capture_output=True,text=True)
(h/'cli-response.txt').write_text(p.stdout+p.stderr);s.update(state='submitted' if p.returncode==0 else 'failed_or_unknown',exit_code=p.returncode);r.write_text(json.dumps(s,indent=2)+'\n');print((p.stdout+p.stderr)[-2500:]);raise SystemExit(p.returncode)
