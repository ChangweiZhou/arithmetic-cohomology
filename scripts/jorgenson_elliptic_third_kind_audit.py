#!/usr/bin/env python3
"""Independent numeric/symbolic audit of an elliptic-normalization third-kind differential.

NOT Lean elaboration and NOT a construction of the plumbed curve family.
"""
from __future__ import annotations
import random
import sympy as sp
import mpmath as mp

mp.mp.dps = 55
rng = random.Random(20261011)
pi = mp.pi
counts = {'symbolic': 0, 'half_period_zero': 0, 'marked_zero_simple': 0,
          'theta_A': 0, 'theta_B': 0, 'theta_prime_A': 0,
          'theta_prime_B': 0, 'ratio_A': 0, 'ratio_B': 0,
          'third_kind_A': 0, 'third_kind_B': 0, 'residue': 0,
          'A_period': 0, 'B_period': 0}

z, tau, p, q, s = sp.symbols('z tau p q s')
assert sp.expand((tau + 2*(z-p-s)) - (tau + 2*(z-q-s)) + 2*(p-q)) == 0
assert sp.expand(tau + 2*(-(1+tau)/2 + 1) - 1) == 0
assert sp.expand((- (1+tau)/2 + 1 + tau) - (1+tau)/2) == 0
counts['symbolic'] += 3

N=24
def theta(u,t):
    return mp.fsum(mp.exp(pi*1j*(n*n*t+2*n*u)) for n in range(-N,N+1))
def theta_prime(u,t):
    return mp.fsum((2*pi*1j*n)*mp.exp(pi*1j*(n*n*t+2*n*u)) for n in range(-N,N+1))
def shift(t):return (1+t)/2
def M(t,p,z):return theta(z-p-shift(t),t)
def D(t,p,z):return theta_prime(z-p-shift(t),t)
def F(t,p,q,z):return M(t,p,z)/M(t,q,z)
def K(t,p,q,z):return D(t,p,z)/M(t,p,z)-D(t,q,z)/M(t,q,z)
def check(a,b,eps=mp.mpf('1e-42')):
    assert abs(a-b)<eps,(a,b,abs(a-b))

for i in range(72):
    t=mp.mpc(rng.uniform(-.3,.3),rng.uniform(.82,1.34))
    P=mp.mpc(rng.uniform(.08,.25),rng.uniform(.05,.17))
    Q=mp.mpc(rng.uniform(.47,.7),rng.uniform(.20,.32))
    zz=mp.mpc(rng.uniform(.25,.5),rng.uniform(.41,.6))
    s=shift(t)
    check(theta(-s,t),0);counts['half_period_zero']+=1
    check(M(t,P,P),0);counts['marked_zero_simple']+=1
    assert abs(D(t,P,P))>mp.mpf('.05')
    x=zz-P-s
    factor=mp.exp(-pi*1j*(t+2*x))
    check(M(t,P,zz+1),M(t,P,zz));counts['theta_A']+=1
    check(M(t,P,zz+t),factor*M(t,P,zz));counts['theta_B']+=1
    check(D(t,P,zz+1),D(t,P,zz));counts['theta_prime_A']+=1
    check(D(t,P,zz+t),factor*(D(t,P,zz)-2*pi*1j*M(t,P,zz)));counts['theta_prime_B']+=1
    check(F(t,P,Q,zz+1),F(t,P,Q,zz));counts['ratio_A']+=1
    check(F(t,P,Q,zz+t),mp.exp(2*pi*1j*(P-Q))*F(t,P,Q,zz));counts['ratio_B']+=1
    check(K(t,P,Q,zz+1),K(t,P,Q,zz));counts['third_kind_A']+=1
    check(K(t,P,Q,zz+t),K(t,P,Q,zz));counts['third_kind_B']+=1

# Numeric local residue check. We check the expected first-order limit,
# not an unproven exact equality for finite epsilon.
t=mp.mpc('.19','.98');P=mp.mpc('.22','.12');Q=mp.mpc('.57','.25')
for base,res in [(P,1),(Q,-1)]:
    for epsilon in [mp.mpf('1e-3'),mp.mpf('1e-4'),mp.mpf('1e-5'),mp.mpf('1e-6')]:
        value=epsilon*K(t,P,Q,base+epsilon)
        assert abs(value-res)<3*epsilon
        counts['residue']+=1

# For a basepoint not crossing either marked point, the A and B integrals
# give the normalized third-kind periods. The B value is branch-dependent.
base=mp.mpc('.05','.10')
A=mp.quad(lambda v:K(t,P,Q,base+v),[0,1])/(2*pi*1j)
B=mp.quad(lambda v:K(t,P,Q,base+t*v)*t,[0,1])/(2*pi*1j)
check(A,0,mp.mpf('2e-26'));counts['A_period']+=1
check(B,P-Q,mp.mpf('2e-26'));counts['B_period']+=1
print('PASS', counts, 'TOTAL',sum(counts.values()))
print('A-period/(2pi i):',mp.nstr(A,16))
print('B-period/(2pi i):',mp.nstr(B,16), 'marked difference:', P-Q)
