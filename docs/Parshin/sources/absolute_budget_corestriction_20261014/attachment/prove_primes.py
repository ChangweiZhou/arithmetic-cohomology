import json,glob,time,signal,math
from pathlib import Path
import sympy as s
R=Path(__file__).resolve().parent
certs={}; skipped=[]
def prove(n):
 n=int(n);k=str(n)
 if k in certs:return True
 if n<2:return False
 if n<10000:
  if any(n%d==0 for d in range(2,math.isqrt(n)+1)):return False
  certs[k]={'kind':'trial'};return True
 fac=s.factorint(n-1,limit=100000)
 known={}
 for q,e in sorted(fac.items(),reverse=True):
  if s.isprime(q) and prove(q):known[int(q)]=int(e)
  F=math.prod(q**e for q,e in known.items())
  if F*F>n:break
 F=math.prod(q**e for q,e in known.items())
 if F*F<=n:return False
 witnesses={}
 for q in known:
  for a in range(2,500):
   if pow(a,n-1,n)==1 and math.gcd(pow(a,(n-1)//q,n)-1,n)==1:
    witnesses[str(q)]=a;break
  else:return False
 certs[k]={'kind':'pocklington','factors':{str(q):e for q,e in known.items()},'witnesses':witnesses,'remainder':str((n-1)//F)}
 return True
ps=set()
for p in R.glob('factor_*.json'):
 j=json.loads(p.read_text())
 for q,good in j['probable_primes'].items():
  if good:ps.add(int(q))
def timeout(*args):raise TimeoutError()
signal.signal(signal.SIGALRM,timeout)
for p in sorted(ps):
 signal.alarm(8);t=time.time()
 try:ok=prove(p)
 except TimeoutError:ok=False
 finally:signal.alarm(0)
 print(p,ok,round(time.time()-t,3),flush=True)
 if not ok:skipped.append(str(p))
 (R/'prime_certificates.json').write_text(json.dumps({'certificates':certs,'skipped':skipped},indent=2))
