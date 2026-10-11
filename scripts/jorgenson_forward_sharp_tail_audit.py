#!/usr/bin/env python3
"""Forward Jorgenson: independently validate strong Gaussian normal tail.
Mathematical/numerical regression only; NOT Lean elaboration/kernel verification.
"""
from mpmath import mp
import random
mp.dps=55
rng = random.Random(20261011)
counts={'square_growth': 0, 'term_bound': 0, 'normal_tail': 0,
        'complex_slice_tail': 0, 'full_theta_sub_normalization': 0}

def theta_term(m, n, B, c, w):
    return mp.exp(mp.pi * 1j * (m*m*B + 2*m*n*c + n*n*w))

def slice_sum(n,B,c,w,d,M=16):
    mid=int(mp.nint(-n*d))
    return mp.fsum(theta_term(m,n,B,c,w) for m in range(mid-M,mid+M+1))

for _ in range(90):
    a=mp.mpf(str(rng.uniform(.45, 2.7)))
    kappa=mp.mpf(str(rng.uniform(.24, 3.4)))
    d=mp.mpf(str(rng.uniform(-2.5,2.5)))
    B=mp.mpc(str(rng.uniform(-2,2)), a)
    c=mp.mpc(str(rng.uniform(-2,2)), a*d)
    w=mp.mpc(str(rng.uniform(-2,2)), a*d*d+kappa)
    C=2/(1-mp.exp(-mp.pi*a))
    N=rng.randrange(0,8)
    base=mp.exp(-mp.pi*kappa*(N+1)**2)
    q=mp.exp(-mp.pi*kappa*(2*N+3))
    strong=2*C*base/(1-q)
    weak=2*C*mp.exp(-mp.pi*kappa*(N+1))/(1-mp.exp(-mp.pi*kappa))
    assert strong <= weak + mp.mpf('1e-47')
    for j in range(9):
        y=N+1+j
        assert y*y >= (N+1)**2+(2*N+3)*j
        counts['square_growth']+=1
        exact=mp.exp(-mp.pi*kappa*y*y)
        envelope=base*q**j
        assert exact <= envelope + mp.mpf('1e-48')
        counts['term_bound']+=1
    normal=2*mp.fsum(mp.exp(-mp.pi*kappa*n*n) for n in range(N+1,35))
    assert normal <= 2*base/(1-q)+mp.mpf('1e-48')
    counts['normal_tail']+=1
    full_tail=mp.fsum(slice_sum(n,B,c,w,d) for n in range(-26,27) if abs(n)>N)
    assert abs(full_tail)<=strong+mp.mpf('1e-45')
    counts['complex_slice_tail']+=1
    if N==0:
        norm=slice_sum(0,B,c,w,d)
        full=mp.fsum(slice_sum(n,B,c,w,d) for n in range(-26,27))
        assert abs(full-norm)<=strong+mp.mpf('1e-45')
        counts['full_theta_sub_normalization']+=1

print('PASS',counts,'TOTAL',sum(counts.values()))
print('Sharp tail sample a=1.1, kappa=1.3, N=4:')
a,kappa,N=map(mp.mpf,['1.1','1.3','4']);C=2/(1-mp.exp(-mp.pi*a))
sharp=2*C*mp.exp(-mp.pi*kappa*(N+1)**2)/(1-mp.exp(-mp.pi*kappa*(2*N+3)))
coarse=2*C*mp.exp(-mp.pi*kappa*(N+1))/(1-mp.exp(-mp.pi*kappa))
print('  strong',mp.nstr(sharp,14),'old',mp.nstr(coarse,14),'improvement',mp.nstr(coarse/sharp,12))
