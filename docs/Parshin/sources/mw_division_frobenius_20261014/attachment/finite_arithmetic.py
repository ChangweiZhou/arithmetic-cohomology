"""Exact arithmetic kernel for check_frobenius.py.
Finite fields and Weierstrass group operations; no geometric inference.
"""
from math import isqrt
from functools import reduce
import sympy as s
from pathlib import Path
import json,time

def add(P,Q,p):
 if P is None:return Q
 if Q is None:return P
 x,y=P;xx,yy=Q
 if x==xx and (y+yy)%p==0:return None
 m=((yy-y)*pow(xx-x,-1,p) if x!=xx else (3*x*x+9)*pow(2*y,-1,p))%p
 v=(m*m-x-xx)%p;return v,(m*(x-v)-y)%p

def mul(n,P,p):
 if n<0:return mul(-n,None if P is None else (P[0],-P[1]%p),p)
 a=None
 while n:
  if n&1:a=add(a,P,p)
  P=add(P,P,p);n//=2
 return a

def roots(a,p):return [x for x in range(p) if x*x%p==a%p]
def leg(a,p):
 if a%p==0:return 0
 return 1 if pow(a%p,(p-1)//2,p)==1 else -1

def bcoeff(z,k,p):
 a=[8*(z+4),z*z+16,4*(z-4)]
 r=[64-4*z,16*(z+4),-48,8*(z-4),z+16]
 f=[0]*7
 for i,c in enumerate(a):
  for j,d in enumerate(r):f[i+j]=(f[i+j]+k*c*d)%p
 return f

def ev(c,x,p):
 a=0
 for b in c[::-1]:a=(a*x+b)%p
 return a

def count_B(c,p):
 N1=p+sum(leg(ev(c,x,p),p) for x in range(p))+1+leg(c[-1],p)
 d=next(x for x in range(2,p) if leg(x,p)==-1)
 total=0
 for a in range(p):
  for b in range(p):
   u=v=0
   for h in c[::-1]:u,v=(u*a+v*b*d+h)%p,(u*b+v*a)%p
   total+=leg(u*u-d*v*v,p)
 N2=p*p+total+2
 return N1,N2

def source_sum(k,p):
 count=0;S=None;Tp=(4,-10%p)
 for x in range(p):
  ff=((x*x+2)*(x*x-8*x-2))%p
  for e in roots(ff,p):
   X=(e+x*x-4*x)*pow(2,-1,p)%p
   Y=((e+x*x-4*x-8)*(1-x*pow(2,-1,p))+10)%p
   n=1+leg(k*x-e,p)
   count+=n; S=add(S,mul(n,(X,Y),p),p)
 count+=3+leg(-1,p)
 S=add(S,mul(2,Tp,p),p)
 return count,S

def run(p,z):
 if z*(z-4)*(z+16)*(z*z+16)*(z*z+144)*(z*z-48)%p==0:return None
 kr=roots(-z*(z*z+144)*pow(z*z+16,-1,p),p)
 kappas=roots(3*(z*z-48),p)
 if not kr or not kappas:return None
 k=kr[0];kap=kappas[0]
 if (k**4-432)%p==0:return None
 coef=bcoeff(z,k,p)
 N1,N2=count_B(coef,p)
 a=p+1-N1;b=(N2-p*p-1+a*a)//2
 DD=a*a-4*b+8*p
 if DD<0 or DD%2:return None
 d=isqrt(DD//2)
 if not d or DD!=2*d*d or b%p==0:return None
 t=s.Symbol('t'); poly=s.Poly(t**4-a*t**3+b*t*t-p*a*t+p*p,t)
 if not poly.is_irreducible:return None
 # Cartier in exact convention matching source
 pw=s.Poly.from_list(coef[::-1],t,modulus=p)**((p-1)//2)
 Cart=s.Matrix([[int(pw.nth((r+1)*p-1-j))%p for r in range(2)] for j in range(2)])
 E=(-s.Matrix([[-2*z,z-12],[2*z+24,2*z]])*pow(kap,-1,p)).applyfunc(lambda x:int(x)%p)
 H=(2*Cart-a*s.eye(2)).applyfunc(lambda x:int(x)%p)
 eps=next((sg for sg in (1,-1) if (sg*d*E).applyfunc(lambda x:int(x)%p)==H),None)
 if eps is None:return {'bad_sign':True,'p':p,'z':z,'a':a,'b':b,'d':d,'Cart':str(Cart),'E':str(E)}
 # 2(F+V)-a = eps*d*e_B
 Cn,S=source_sum(k,p)
 eta=3*(z*z-48)%p
 P=(-144*z*pow(eta,-1,p)%p,108*k*(z*z+16)*pow(eta*kap,-1,p)%p)
 N_E=p+1+sum(leg(x*x*x+9*x,p) for x in range(p))
 aE=p+1-N_E
 assert Cn==p+1-a-aE
 T=(4,-10%p)
 target=mul(eps,add(mul(2*Cn,T,p),mul(-4,S,p),p),p)
 # d*Q = target
 cur=None; order=None; hits=[]
 for j in range(N_E+1):
  if cur==target:hits.append(j)
  if j>0 and cur is None:order=j;break
  cur=add(cur,P,p)
 return {'p':p,'z':z,'k':k,'kappa':kap,'a_B':a,'b_B':b,'d':d,'sign':eps,'N_E':N_E,'N_C':Cn,'sum':S,'P':P,'order_P':order,'dQ':target,'residues_d_c':hits,'two_matches':mul(2*d,P,p)==target,'minus_two_matches':mul(-2*d,P,p)==target}

