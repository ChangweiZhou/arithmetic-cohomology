from fractions import Fraction
import sympy as sp
from pathlib import Path
import json
class F:
 p=11;d=2;ext=False
 def __init__(self,a=0,b=0):
  if isinstance(a,F):a,b=a.a,a.b
  self.a=int(a)%self.p;self.b=int(b)%self.p
 def __add__(self,o):o=F(o);return F(self.a+o.a,self.b+o.b)
 __radd__=__add__
 def __neg__(self):return F(-self.a,-self.b)
 def __sub__(self,o):return self+-F(o)
 def __rsub__(self,o):return F(o)+-self
 def __mul__(self,o):o=F(o);return F(self.a*o.a+self.d*self.b*o.b,self.a*o.b+self.b*o.a)
 __rmul__=__mul__
 def __pow__(self,n):
  if n<0:return self.inv()**(-n)
  r=F(1);x=self
  while n:
   if n&1:r=r*x
   x=x*x;n//=2
  return r
 def inv(self):dd=pow((self.a*self.a-self.d*self.b*self.b)%self.p,-1,self.p);return F(self.a*dd,-self.b*dd)
 def __truediv__(self,o):return self*F(o).inv()
 def __rtruediv__(self,o):return F(o)*self.inv()
 def __bool__(self):return self.a!=0 or self.b!=0
 def __eq__(self,o):o=F(o);return self.a==o.a and self.b==o.b
 def __hash__(self):return hash((self.a,self.b))
 def ser(self):return [self.a,self.b]
def add(P,Q):
 if P is None:return Q
 if Q is None:return P
 x,y=P;xx,yy=Q
 if x==xx and y==-yy:return None
 m=(yy-y)/(xx-x) if x!=xx else (3*x*x+9)/(2*y)
 v=m*m-x-xx;return (v,m*(x-v)-y)
def neg(P):return None if P is None else(P[0],-P[1])
def mul(n,P):
 if n<0:return mul(-n,neg(P))
 v=None
 while n:
  if n&1:v=add(v,P)
  P=add(P,P);n//=2
 return v
def pointstr(P):return None if P is None else[P[0].ser(),P[1].ser()]
def char(a,size):
 if not a:return 0
 v=a**((size-1)//2)
 assert v==1 or v==-1
 return 1 if v==1 else -1
def count_shadow(p,k,n,z=None):
 F.p=p;F.d=next(d for d in range(2,p) if pow(d,(p-1)//2,p)==p-1)
 elems=[F(a,b) for a in range(p) for b in (range(p) if n==2 else range(1))]
 sq={}
 for a in elems:sq.setdefault(a*a,[]).append(a)
 S=None;cc=0;ec=0;bc=0
 for x in elems:
  f0=(x*x+2)*(x*x-8*x-2)
  for e in sq.get(f0,[]):
   xx=(e+x*x-4*x)/2
   aux=e+x*x-4*x-8
   yy=aux*(1-x/2)+10
   assert yy*yy==xx**3+9*xx
   w=1+char(k*x-e,p**n); cc+=w;ec+=1;S=add(S,mul(w,(xx,yy)))
  if z is not None:
   R=(z+16)*x**4+8*(z-4)*x**3-48*x*x+16*(z+4)*x-4*z+64
   f=k*((z-4)*x+8)*(4*x+z+4)*R
   bc+=1+char(f,p**n)
 # quartic E has two rational infinity points, latter T=(4,-10)
 ec+=2;cc+=3+char(F(-1),p**n); S=add(S,(F(4),F(-10)));S=add(S,(F(4),F(-10)))
 if z is not None:bc+=1+char(F(4*k*(z-4)*(z+16)),p**n)
 assert S is None or (S[0].b==S[1].b==0)
 return cc,ec,bc,S
