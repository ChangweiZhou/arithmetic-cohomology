import sympy as s, json,sys,math
from pathlib import Path
from fractions import Fraction
from local_fields import F,J,trim,sub,mul,rem,gcd,deriv,binary_sqfree4,evalpoly
root=Path(__file__).resolve().parent
source=root/'inputs'
from gluing_formula import gluing_coefficients,reconstruction_scalar
q=s.symbols('q');i=s.I
N=4*(q-2)*(q+1)*(q*q+2*q+10)*(5*q*q-2*q+2)
D=(q*q+2)*(q*q+8*q-2)*(q**4-4*q**3+8*q*q+8*q+4)*(17*q**4+20*q**3-24*q*q-40*q+68)
Vp=[7*q*q+8*q-8,q**3+8*q*q+10*q+12,q**4+2*q*q-4*q+2]
V=s.prod(Vp)
data=next(iter(json.loads((source/'gluing_variants.json').read_text()).values()))
# compile rational polynomials over Gaussian rationals
rats=[]
for key in ['beta','a','b']:
 expr=s.cancel(s.sympify(data[key]),extension=i)
 nd=s.fraction(expr)
 rats.append([[ (Fraction(s.re(c)),Fraction(s.im(c))) for c in s.Poly(n,q,extension=i).all_coeffs()] for n in nd])
matrices=[(r['word'],[s.sympify(x) for x in r['matrix']]) for r in json.loads((root/'deck_result.json').read_text())]

def cv(c,ii):return F(Fraction(s.re(c)))+F(Fraction(s.im(c)))*ii

def ratval(coeff,x,ii):
 values=[]
 for part in coeff:
  r=J()
  for a,b in part:r=r*x+J(F(a)+F(b)*ii)
  values.append(r)
 return values[0]/values[1]

def at(x,ii):
 beta,a,b=[ratval(co,J(x,1),ii) for co in rats]
 co=gluing_coefficients(J(-1),beta,a,b)
 aa=co[(4,0,0)]
 h=[co[(2,0,2)],co[(2,1,1)],co[(2,2,0)]]
 h4=[co[(0,j,4-j)] for j in range(5)]
 gg=[sum((h[j]*h[k] for j in range(3) for k in range(3) if j+k==t),J())-4*aa*h4[t] for t in range(5)]
 sig=27*J(ii)*reconstruction_scalar(J(-1),beta,a,b)
 return aa,h,h4,gg,sig

def check_one(row,p):
 F.p=p;ii=F(s.sqrt_mod(-1,p,all_roots=True)[0]) if p%4==1 else F(0,1)
 u,v=int(row['u']),int(row['v'])
 if u%p==0 or v%p==0 or (v**4-432*u**4)%p==0:return None
 ww=(v*pow(u,-1,p))**2%p
 pp=s.Poly(N*N-ww*D,q,modulus=p)
 roots=[]
 for j,vj in enumerate(Vp):
  gd=s.gcd(s.Poly(vj,q,modulus=p),pp)
  if gd.degree()==1:roots.append((j,F(int(-gd.nth(0)*s.invert(gd.nth(1),p)))))
 if not roots:return None
 for j,x in roots:
  try:
   tuples=[];images=[]
   for word,m in matrices:
    a,b,c,d=[cv(t,ii) for t in m];im=(a*x+b)/(c*x+d);images.append(im)
    aa,h,h4,gg,sig=at(im,ii)
    h=[x.v for x in h];h4=[x.v for x in h4];g0=[x.v for x in gg];gd=[x.d for x in gg]
    if word=='id':
     assert aa.v and not any(g0) and h[1]**2-4*h[0]*h[2]
     assert binary_sqfree4(gd) and len(gcd(gd,h))==1
     if len(trim(gd))==4:assert h[2]
     assert not sig.v and sig.d
     tuples.append({'word':word,'q':im.pair(),'type':'smooth hyperelliptic after stabilization','branch':[a.pair() for a in gd],'conic':[ (2*aa.v).pair()]+[a.pair() for a in h],'sigma_derivative':sig.d.pair()})
    else:
     assert aa.v and binary_sqfree4(h4) and binary_sqfree4(g0)
     assert sig.v
     tuples.append({'word':word,'q':im.pair(),'type':'smooth plane quartic','H4':[a.pair() for a in h4],'G':[a.pair() for a in g0]})
   assert len({tuple(x.pair()) for x in images})==12
   poly=s.Poly(Vp[j],q)
   dv=int(row['v'])**4-432*int(row['u'])**4
   assert dv%p and u%p and v%p
   return {'row':row['index'],'p':str(p),'i':ii.pair(),'root':x.pair(),'factor_degree':j+2,'places':tuples}
  except (AssertionError,ZeroDivisionError):
   continue
 return None

j=json.loads((source/'field_account_results.json').read_text())
rows=j['rows'];ans=[]
witnesses={7:31,9:71,10:31,11:31,13:31,20:137,40:43,60:47,80:457}
for row in rows:
 p=witnesses[row['index']]
 assert p>=5 and all(p%d for d in range(2,math.isqrt(p)+1))
 ansrow=check_one(row,p)
 assert ansrow is not None, (row['index'],p)
 n=abs(math.prod(int(b) for b in row['B_factors']));m=0
 while n%p==0:m+=1;n//=p
 assert m==1
 ansrow['B_valuation']=m
 ans.append(ansrow)
 print('row',row['index'],'prime',p,'q',ansrow['root'],'one hyperelliptic and eleven smooth quartics')
(root/'local_moduli_results.json').write_text(json.dumps(ans,indent=2))
print(json.dumps({'parameters':len(ans),'local_curve_type_certificates':sum(len(x['places']) for x in ans),'trial_proved_primes':len(set(witnesses.values()))}))
