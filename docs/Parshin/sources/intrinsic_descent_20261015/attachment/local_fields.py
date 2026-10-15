from fractions import Fraction
class F:
    p=3
    def __init__(self,a=0,b=0):
        if isinstance(a,F):self.a,self.b=a.a,a.b;return
        if isinstance(a,Fraction):a=a.numerator*pow(a.denominator,-1,self.p)
        self.a=int(a)%self.p;self.b=int(b)%self.p
    def __add__(self,o):o=F(o);return F(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return F(-self.a,-self.b)
    def __sub__(self,o):return self+-F(o)
    def __rsub__(self,o):return F(o)+-self
    def __mul__(self,o):o=F(o);return F(self.a*o.a-self.b*o.b,self.a*o.b+self.b*o.a)
    __rmul__=__mul__
    def inv(self):
        norm=(self.a*self.a+self.b*self.b)%self.p
        if not norm:raise ZeroDivisionError()
        ni=pow(norm,-1,self.p);return F(self.a*ni,-self.b*ni)
    def __truediv__(self,o):return self*F(o).inv()
    def __rtruediv__(self,o):return F(o)*self.inv()
    def __pow__(self,n):
        if n<0:return self.inv()**(-n)
        r=F(1);a=self
        while n:
            if n&1:r=r*a
            a=a*a;n//=2
        return r
    def __eq__(self,o):o=F(o);return self.a==o.a and self.b==o.b
    def __bool__(self):return self.a!=0 or self.b!=0
    def __repr__(self):return f'[{self.a},{self.b}]'
    def pair(self):return [self.a,self.b]
class J:
    def __init__(self,a=0,d=0):
        if isinstance(a,J):self.v,self.d=a.v,a.d
        else:self.v,self.d=F(a),F(d)
    def __add__(self,o):o=J(o);return J(self.v+o.v,self.d+o.d)
    __radd__=__add__
    def __neg__(self):return J(-self.v,-self.d)
    def __sub__(self,o):return self+-J(o)
    def __rsub__(self,o):return J(o)+-self
    def __mul__(self,o):o=J(o);return J(self.v*o.v,self.d*o.v+self.v*o.d)
    __rmul__=__mul__
    def inv(self):iv=self.v.inv();return J(iv,-self.d*iv*iv)
    def __truediv__(self,o):return self*J(o).inv()
    def __rtruediv__(self,o):return J(o)*self.inv()
    def __pow__(self,n):
        if n<0:return self.inv()**(-n)
        r=J(1);a=self
        while n:
            if n&1:r=r*a
            a=a*a;n//=2
        return r

def trim(a):
 a=[F(x) for x in a]
 while a and not a[-1]:a.pop()
 return a

def sub(a,b):
 return trim([(a[j] if j<len(a) else F())-(b[j] if j<len(b) else F()) for j in range(max(len(a),len(b)))])
def mul(a,b):
 r=[F() for _ in range(max(len(a)+len(b)-1,0))]
 for j,x in enumerate(a):
  for k,y in enumerate(b):r[j+k]=r[j+k]+x*y
 return trim(r)
def rem(a,b):
 a=trim(a);b=trim(b)
 if not b:raise ZeroDivisionError()
 while len(a)>=len(b):
  factor=a[-1]/b[-1];n=len(a)-len(b)
  for j,c in enumerate(b):a[j+n]=a[j+n]-factor*c
  a=trim(a)
 return a
def gcd(a,b):
 a,b=trim(a),trim(b)
 while b:a,b=b,rem(a,b)
 return [x/a[-1] for x in a] if a else []
def deriv(a):return trim([j*a[j] for j in range(1,len(a))])
def binary_sqfree4(a):
 a=trim(a)
 return len(a) in [4,5] and len(gcd(a,deriv(a)))==1

def evalpoly(a,x):
 r=F()
 for c in reversed(a):r=r*x+c
 return r
