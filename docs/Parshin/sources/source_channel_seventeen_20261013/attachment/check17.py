from pathlib import Path
import sys,json
import sympy as s
sys.path.insert(0,str(Path(__file__).parent/'inputs/focused_double_squeeze_20261013'))
from gluing_jets import K,q,I,cs,jet
from gluing_formula import reconstruction_scalar
from gluing_jets import BB,aa,bb
p=17; M=p*p; u=451080529;v=9184114578
z=-16*(q-2)**2*(q+1)**2/((q*q+2)*(q*q+8*q-2))
w=-z*(z*z+144)/(z*z+16)
sig=27*I*reconstruction_scalar(K(-1),BB,aa,bb)
ar=8*(z-4)/(z+16);br=-48/(z+16);cr=16*(z+4)/(z+16);dr=(64-4*z)/(z+16);w0=80/(z+16)
opp=-(cr+2*q*(br-w0)+ar*q*q)/(ar*q+2*q*q+w0)-q
sq=lambda x:x*x+(ar+q+opp)*x+dr/(q*opp)
diff=I*3456*z*(z*z+144)/((z+16)**3*(q-opp)*sq(q)*sq(opp))
qp=(-ar-q-opp+diff)/2
r1=-8/(z-4);r2=-(z+4)/4
mob=(qp-r2)/(qp-opp)
R=lambda x:(z+16)*x**4+8*(z-4)*x**3-48*x*x+16*(z+4)*x-4*z+64
lb=(z-4)*(r2-r1)*R(r2)*mob*(r2-opp)
rows=[];checks=[]
def check(n,b):
 if not b:raise AssertionError(n)
 checks.append(n)
def cv(c,ii,n):
 re,im=s.expand(c).as_real_imag(); a=s.Rational(re);b=s.Rational(im)
 return (int(a.p)*pow(int(a.q),-1,n)+ii*int(b.p)*pow(int(b.q),-1,n))%n
class F:
 mod=p;d=0
 def __init__(self,a=0,b=0):
  if isinstance(a,F):a,b=a.a,a.b
  self.a=int(a)%self.mod;self.b=int(b)%self.mod
 def __add__(self,o):
  o=F(o);return F(self.a+o.a,self.b+o.b)
 __radd__=__add__
 def __neg__(self):return F(-self.a,-self.b)
 def __sub__(self,o):return self+-F(o)
 def __rsub__(self,o):return F(o)+-self
 def __mul__(self,o):
  o=F(o);return F(self.a*o.a+self.d*self.b*o.b,self.a*o.b+self.b*o.a)
 __rmul__=__mul__
 def __pow__(self,n):
  if n<0:return self.inv()**(-n)
  r=F(1);x=self
  while n:
   if n&1:r=r*x
   x=x*x;n//=2
  return r
 def inv(self):
  den=(self.a*self.a-self.d*self.b*self.b)%self.mod
  dd=pow(den,-1,self.mod);return F(self.a*dd,-self.b*dd)
 def __truediv__(self,o):return self*F(o).inv()
 def __eq__(self,o):
  o=F(o);return self.a==o.a and self.b==o.b
 def __bool__(self):return self.a!=0 or self.b!=0
 def pair(self):return [self.a,self.b]
def trim(f):
 while f and not f[-1]:f.pop()
 return f
def gcd(f,g):
 f,g=trim(f[:]),trim(g[:])
 while g:
  rem=f[:]
  while len(rem)>=len(g):
   off=len(rem)-len(g);c=rem[-1]/g[-1]
   for j,x in enumerate(g):rem[off+j]-=c*x
   trim(rem)
  f,g=g,rem
 return f
for ii0 in [4,13]:
 ii=(ii0-(ii0*ii0+1)*pow(2*ii0,-1,M))%M
 check(f'i lifted {ii0}',(ii*ii+1)%M==0)
 for sign in [-1,1]:
  q0=-1+sign*3*s.I
  wj=jet(w,q0,3);w2=cv(wj[2],ii,p)
  d=(v//p*pow(u,-1,p))**2*pow(w2,-1,p)%p
  check(f'unramified f2 {ii0} {sign}',pow(d,(p-1)//2,p)==p-1)
  lj=jet(lb,q0,8);nl=min(lj)
  check(f'involution twist even and leading unit {ii0} {sign}',(-1-nl)%2==0 and cv(lj[nl],ii,p)!=0)
  F.d=d;F.mod=M
  coeff={}
  for (a,b,c),cc in cs.items():
   delta=a+b-6 if sign==-1 else 12-2*a-b
   jj=jet(cc,q0,1-delta)
   check(f'coefficient integral {ii0} {sign} {a}{b}{c}',not jj or min(jj)+delta>=0)
   coeff[(a,b,c)]=F(cv(jj.get(-delta,s.S(0)),ii,M),p*cv(jj.get(1-delta,s.S(0)),ii,M))
  aa4=coeff[(4,0,0)];h2=[coeff[(2,j,2-j)] for j in range(3)];h4=[coeff[(0,j,4-j)] for j in range(5)]
  G=[sum((h2[j]*h2[k] for j in range(3) for k in range(3) if j+k==n),F(0))-4*aa4*h4[n] for n in range(5)]
  check(f'double conic {ii0} {sign}',all(g.a%p==g.b%p==0 for g in G))
  gcoeff=[(g.a//p,g.b//p) for g in G]
  conic=[x.a%p for x in h2];acon=aa4.a%p
  sj=jet(sig,q0,20);ns=min(sj)
  su=F(cv(sj[ns],ii,M),p*cv(sj.get(ns+1,0),ii,M))
  check(f'odd normalized sigma {ii0} {sign}',ns%2==0 and su.a%p==su.b%p==0 and bool(su))
  F.mod=p
  gf=[F(*g) for g in gcoeff];hf=[F(c) for c in conic]
  check(f'conic nonsingular {ii0} {sign}',acon!=0 and (conic[1]**2-4*conic[0]*conic[2])%p!=0)
  check(f'quartic degree4 {ii0} {sign}',bool(gf[-1]))
  check(f'branch squarefree {ii0} {sign}',len(gcd(gf,[j*gf[j] for j in range(1,5)]))==1)
  check(f'branch projection disjoint {ii0} {sign}',len(gcd(gf,hf))==1)
  row=dict(i=ii0,i_lift=ii,label_sign=sign,q0_mod17=(-1+sign*3*ii0)%p,
    residue_field=f'F17[t]/(t^2-{d})',m_over_17='t',conic_X2=2*acon%p,conic_YZ_ascending=conic,
    G_over_17_mod17=[f.pair() for f in gf],raw_sigma_m_order=ns,
    raw_sigma_order=ns+1,normalized_sigma_over_17=[su.a//p,su.b//p],
    involution_twist_order=-1-nl,residue_degree=2,base_ramification=1,extension_ramification=2,
    normalized_contact='1/2',D0=0,D1=0)
  rows.append(row);print(row,flush=True)
res=dict(checks=checks,check_count=len(checks),rows=rows,
  normalized_contact_total='log(17)/6',normalized_quadratic_different_total='log(17)/6',
  contact_minus_9_over_4_d='-5*log(17)/24',complete_D0_at17=0,complete_D1_at17='7*log(17)/12')
Path(__file__).with_name('check17_results.json').write_text(json.dumps(res,indent=2)+'\n')
print('PASS',len(checks))
