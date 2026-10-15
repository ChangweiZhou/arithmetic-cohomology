from fractions import Fraction as F
from math import gcd,log
import sympy as s,json
from pathlib import Path
R=Path(__file__).parent
rows=[]
for m in [2,4]:
 base=10**180;r=int(s.integer_nthroot(432*base**(4*m),4*m)[0]);lo=F(r,base);hi=F(r+1,base)
 pm,pc,qm,qc=0,1,1,0
 for j in range(21):
  a=lo.numerator//lo.denominator;assert a==hi.numerator//hi.denominator
  pn=a*pc+pm;qn=a*qc+qm;lo,hi=1/(hi-a),1/(lo-a)
  if qc:
   det=pn*qc-pc*qn;A=((qc-pc)*det)%95 or 95;B=((pn-qn)*det)%95 or 95
   S=A*pn+B*pc;T=A*qn+B*qc;d=gcd(S,T);S//=d;T//=d
   v=S**m;u=T**m;Delta=v**4-432*u**4
   H=log(v);L=4*log(u)-log(abs(Delta));pos=abs(Delta)**5*v*v<u**20
   if pos and H<100:
    rows.append(dict(power=m,index=j,S=str(S),T=str(T),u=str(u),v=str(v),Delta=str(Delta),H=H,L=L,LH=L/H,digits=len(str(abs(Delta)))))
  pm,pc,qm,qc=pc,pn,qc,qn
(R/'small_candidates.json').write_text(json.dumps(rows,indent=2))
print([(a['power'],a['index'],a['digits'],a['H'],a['LH']) for a in rows])
