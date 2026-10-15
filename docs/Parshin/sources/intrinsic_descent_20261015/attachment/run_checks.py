from pathlib import Path
import subprocess,sys,json,hashlib,time
ROOT=Path(__file__).resolve().parent
logs=[];start=time.monotonic()
for script in ['check_deck.py','check_moduli.py','check_arithmetic.py']:
 p=subprocess.run([sys.executable,str(ROOT/script)],cwd=ROOT,capture_output=True,text=True)
 logs.append(script+'\n'+p.stdout+p.stderr)
 if p.returncode:
  print(logs[-1]);raise SystemExit(p.returncode)
(ROOT/'checks.log').write_text('\n'.join(logs))
print('\n'.join(logs))
print('Elapsed seconds',round(time.monotonic()-start,3))
