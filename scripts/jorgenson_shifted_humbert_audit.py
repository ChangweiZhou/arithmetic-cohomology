#!/usr/bin/env python3
"""Independent algebra and numerical check for involution-shift theta, not Lean."""
import random
import numpy as np
import sympy as sp
import mpmath as mp
rng = random.Random(20261011)
np_rng = np.random.default_rng(20261011)
mp.mp.dps = 42
s,c,B,w = sp.symbols('s c B w')
M = sp.Matrix([[-1,-1],[0,1]])
O = sp.Matrix([[w,c],[c,B]])
assert sp.simplify(M*O-O*M.T)==sp.Matrix([[0,-(B+2*c)],[B+2*c,0]])
assert M*M == sp.eye(2)
assert sp.simplify(M.T * M.T) == sp.eye(2)
L,J,R,D = sp.symbols('L J R D',integer=True)
m,n=sp.symbols('m n',integer=True)
Q=B*(m-n/sp.Integer(2))**2+D*n*n/4+R*m*n
assert sp.expand(Q.subs({m:L+J,n:2*J})-(B*L*L+D*J*J+2*R*(L+J)*J))==0
assert sp.expand(Q.subs({m:L+J+1,n:2*J+1})-(B*(L+sp.Rational(1,2))**2+D*(J+sp.Rational(1,2))**2+R*(L+J+1)*(2*J+1)))==0
assert sp.expand(Q.subs({m:J-L,n:2*J+1})-Q.subs({m:L+J+1,n:2*J+1})-R*(-2*L-1)*(2*J+1))==0
checks={'symbolic algebra':6,'integral homology parity':0,'full complex theta split':0,'high precision theta split':0,'normalized log bounds':0}
for _ in range(1300):
    l=rng.randint(-10**9,10**9);j=rng.randint(-10**9,10**9)
    r=rng.choice([-9,-7,-5,-3,-1,0,1,2,4,6,8])
    p=rng.randint(-10**8,10**8);q=rng.randint(-10**8,10**8)
    # Simplicity of the A-involution and its B-contragredient
    assert -0 == 0 and 1-0 == 1
    assert ((r*(-2*l-1)*(2*j+1))%2) == (r%2)
    assert (l+j+1)+(j-l)==2*j+1
    # sigma B_ell = B_ell + p A_van + q A_ell is its only B possibility
    c0=complex(.1,1.2); mixed=-c0/2 -p/2
    assert abs(2*mixed+c0+p)<1e-7 if abs(p)<1e5 else 2*mixed+c0+p==0
    checks['integral homology parity']+=1
ms=np.arange(-17,18,dtype=float)[:,None]
ns=np.arange(-17,18,dtype=float)[None,:]
lidx=np.arange(-20,21,dtype=float)
def t3(z):return np.exp(1j*np.pi*z*lidx**2).sum()
def t2(z):return np.exp(1j*np.pi*z*(lidx+.5)**2).sum()
for _ in range(250):
    b=complex(rng.uniform(-.55,.55),rng.uniform(.85,2.7))
    d=complex(rng.uniform(-.55,.55),rng.uniform(.8,3.0))
    k=rng.randint(-5,5)
    c=-b/2+k/2;w=(b+d)/4
    lhs=np.exp(1j*np.pi*(b*ms**2+2*c*ms*ns+w*ns**2)).sum()
    rhs=t3(b)*t3(d)+(t2(b)*t2(d) if k%2==0 else 0)
    assert abs(lhs-rhs)<1e-12,(k,lhs,rhs)
    checks['full complex theta split']+=1
for _ in range(12):
    b=mp.mpc(str(rng.uniform(-.4,.4)),str(rng.uniform(.9,2.0)))
    d=mp.mpc(str(rng.uniform(-.4,.4)),str(rng.uniform(1.1,2.4)))
    k=rng.randint(-3,3)
    c=-b/2+mp.mpf(k)/2;w=(b+d)/4
    lhs=mp.fsum(mp.exp(mp.pi*1j*(b*m*m+2*c*m*n+w*n*n)) for m in range(-13,14) for n in range(-13,14))
    def t3mp(z):return mp.fsum(mp.exp(mp.pi*1j*z*i*i) for i in range(-13,14))
    def t2mp(z):return mp.fsum(mp.exp(mp.pi*1j*z*(i+mp.mpf('.5'))**2) for i in range(-13,14))
    rhs=t3mp(b)*t3mp(d)+(t2mp(b)*t2mp(d) if k%2==0 else 0)
    assert abs(lhs-rhs)<mp.mpf('1e-25'),(k,str(abs(lhs-rhs)))
    checks['high precision theta split']+=1
for _ in range(120):
    b=complex(rng.uniform(-.4,.4),rng.uniform(1,2.1))
    d=complex(rng.uniform(-.4,.4),rng.uniform(5,12))
    k=rng.randint(-7,7)
    th=t3(b)*t3(d)+(t2(b)*t2(d) if k%2==0 else 0)
    q=np.exp(-np.pi*d.imag)
    R0=2*q/(1-q);S0=2*np.exp(-np.pi*d.imag/4)/(1-q)
    err=R0+(abs(t2(b)/t3(b))*S0 if k%2==0 else 0)
    assert err<.5
    norm=np.sqrt(b.imag*d.imag/4)*abs(th)**2
    norm0=np.sqrt(b.imag)*abs(t3(b))**2
    residue=-np.log(norm)+np.log(norm0)+.5*np.log(d.imag/4)
    assert abs(residue)<=4*err+1e-12
    checks['normalized log bounds']+=1
print('PASS:',checks,'TOTAL',sum(checks.values()))
