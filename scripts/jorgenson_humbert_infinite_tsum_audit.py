#!/usr/bin/env python3
"""Symbolic and numerical audit; not Lean kernel verification."""
import random
import sympy as s
import mpmath as mp
mp.mp.dps=46
rng=random.Random(20261011)
B,D,m,n,l,k=s.symbols('B D m n l k')
Q=B*m*m-B*m*n+(B+D)*n*n/4
assert s.expand(Q-(B*(m-n/2)**2+D*n*n/4))==0
assert s.expand(Q.subs({m:l+k,n:2*k})-B*l*l-D*k*k)==0
assert s.expand(Q.subs({m:l+k+1,n:2*k+1})
 -B*(l+s.Rational(1,2))**2-D*(k+s.Rational(1,2))**2)==0
count={'symbolic':3,'signed parity':0,'theta full':0,'theta2 shift':0,'log metric':0}
for i in range(600):
 L=rng.randint(-10**8,10**8); K=rng.randint(-10**8,10**8)
 p=i%2; M=L+K+p; N=2*K+p
 assert (M-N//2-(N%2),N//2,N%2)==(L,K,p)
 count['signed parity']+=1
def t3(Z):
 return mp.fsum(mp.exp(mp.pi*1j*Z*j*j) for j in range(-14,15))
def t2(Z):
 return mp.fsum(mp.exp(mp.pi*1j*Z*(j+mp.mpf('0.5'))**2) for j in range(-14,15))
for i in range(64):
 b=mp.mpc(str(rng.uniform(-.6,.6)),str(rng.uniform(.68,2.3)))
 d=mp.mpc(str(rng.uniform(-.6,.6)),str(rng.uniform(.67,2.7)))
 lhs=mp.fsum(mp.exp(mp.pi*1j*(b*M*M-b*M*N+(b+d)*N*N/4))
   for N in range(-28,29) for M in range(-28,29))
 assert abs(lhs-(t3(b)*t3(d)+t2(b)*t2(d)))<mp.mpf('1e-36')
 count['theta full']+=1
 shift=mp.exp(mp.pi*1j*b/4)*mp.fsum(
  mp.exp(mp.pi*1j*b*(j*j+j)) for j in range(-14,15))
 assert abs(shift-t2(b))<mp.mpf('1e-37')
 count['theta2 shift']+=1
for i in range(64):
 b=mp.mpc(str(rng.uniform(-.6,.6)),str(rng.uniform(1,2.3)))
 y=mp.mpf(str(rng.uniform(5,12)))
 d=mp.mpc(str(rng.uniform(-.6,.6)),y)
 q=mp.exp(-mp.pi*y)
 R=2*q/(1-q); S=2*mp.exp(-mp.pi*y/4)/(1-q)
 eta=R+abs(t2(b)/t3(b))*S
 assert eta<mp.mpf('.5')
 assert abs(t3(d)-1)<=R+mp.mpf('1e-38')
 assert abs(t2(d))<=S+mp.mpf('1e-38')
 theta=t3(b)*t3(d)+t2(b)*t2(d)
 norm=mp.sqrt(b.imag*y/4)*abs(theta)**2
 norm0=mp.sqrt(b.imag)*abs(t3(b))**2
 residual=-mp.log(norm)+mp.log(norm0)+mp.log(y/4)/2
 assert abs(residual)<=4*eta+mp.mpf('1e-37')
 count['log metric']+=1
print('PASS',count, 'TOTAL',sum(count.values()))
