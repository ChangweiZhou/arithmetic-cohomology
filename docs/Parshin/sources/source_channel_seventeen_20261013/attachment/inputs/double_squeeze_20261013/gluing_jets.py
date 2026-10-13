import json,sys
from pathlib import Path
import sympy as s
from sympy.polys.domains import QQ_I
from gluing_formula import gluing_coefficients,reconstruction_scalar
K=QQ_I.frac_field('q');q=K.gens[0];I=K.convert(s.I);qs=s.symbols('q');t=s.symbols('t');X,Y,Z=s.symbols('X Y Z')
d=next(iter(json.load(open(Path(__file__).parent/'inputs'/'gluing_variants.json')).values()))
BB,aa,bb=[K.from_sympy(s.sympify(d[n])) for n in ['beta','a','b']]
cs=gluing_coefficients(K(-1),BB,aa,bb)
def jet(c,q0,N):
 if not c:return {}
 nn=c.numer.shift(QQ_I.from_sympy(s.sympify(q0))).to_dict();dd=c.denom.shift(QQ_I.from_sympy(s.sympify(q0))).to_dict()
 vn=min(j[0] for j in nn);vd=min(j[0] for j in dd);v=vn-vd
 coeff=[]
 for j in range(max(0,N-v+1)):
  a=nn.get((vn+j,),QQ_I.zero)-sum((dd.get((vd+k,),QQ_I.zero)*coeff[j-k] for k in range(1,j+1)),QQ_I.zero)
  coeff.append(a/dd[(vd,)])
 return {j+v:QQ_I.to_sympy(a) for j,a in enumerate(coeff) if a}

def chart(q0,px=1,py=1,yshift=0,N=4,globaldiv=4):
 out=[s.S(0) for _ in range(N+1)]
 for (a,b,c),coef in cs.items():
  cj=jet(coef,q0,N+globaldiv)
  for n,c0 in cj.items():
   for j in range(b+1):
    e=n+px*a+py*j-globaldiv
    if 0<=e<=N:
     out[e]+=c0*s.binomial(b,j)*yshift**(b-j)*X**a*Y**j*Z**(c+b-j)
 return [s.factor(f,extension=s.I) for f in out]
if __name__=='__main__':
 out=chart(2)
 for j,f in enumerate(out):print(j,f,flush=True)
 json.dump([str(f) for f in out],open(Path(__file__).with_name('q2_chart.json'),'w'),indent=2)
 print('MUS',jet(27*I*reconstruction_scalar(K(-1),BB,aa,bb),2,5),flush=True)
 out2=chart(-1,px=1,py=1,yshift=1,N=2,globaldiv=6)
 for j,f in enumerate(out2):print('MIXED',j,f,flush=True)
