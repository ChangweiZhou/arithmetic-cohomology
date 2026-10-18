#!/usr/bin/env python3
"""Numerical cross-check for Schur-complement Fourier--Jacobi convergence.
This is not Lean kernel verification.
"""
from __future__ import annotations
from math import exp, pi, ceil
import random
from mpmath import mp
rng=random.Random(20261011)
mp.dps=60
checks={"schur_norm":0,"uniform_shifted_gaussian":0,"inner_slice":0,
        "outer_tail":0,"fubini":0}
def gauss(a,u,halfwidth):
    mid=int(mp.nint(-u))
    return mp.fsum(mp.exp(-mp.pi*a*(m+u)**2)
                   for m in range(mid-halfwidth,mid+halfwidth+1))
def term(m,n,B,c,w):
    return mp.exp(mp.pi*1j*(m*m*B+2*m*n*c+n*n*w))
def row(n,B,c,w,d,halfwidth=14):
    mid=int(mp.nint(-n*d))
    return mp.fsum(term(m,n,B,c,w)
                   for m in range(mid-halfwidth,mid+halfwidth+1))
for _ in range(65):
    a=mp.mpf(str(rng.uniform(.5,3.2)))
    d=mp.mpf(str(rng.uniform(-4,4)))
    k=mp.mpf(str(rng.uniform(.35,3.5)))
    B=mp.mpc(str(rng.uniform(-1.6,1.6)),a)
    c=mp.mpc(str(rng.uniform(-1.2,1.2)),a*d)
    w=mp.mpc(str(rng.uniform(-1.6,1.6)),a*d*d+k)
    n=rng.choice([-3,-2,-1,0,1,2,3])
    m=int(mp.nint(-n*d))+rng.randrange(-4,5)
    assert abs(abs(term(m,n,B,c,w))-
        mp.exp(-mp.pi*a*(m+n*d)**2)*mp.exp(-mp.pi*k*n*n))<mp.mpf('1e-53')
    checks["schur_norm"]+=1
    u=mp.mpf(str(rng.uniform(-1000,1000)))
    C=2/(1-mp.exp(-mp.pi*a))
    assert gauss(a,u,16)<=C+mp.mpf('1e-48')
    checks["uniform_shifted_gaussian"]+=1
    assert abs(row(n,B,c,w,d))<=C*mp.exp(-mp.pi*k*n*n)+mp.mpf('1e-48')
    checks["inner_slice"]+=1
    for N in (0,1,2):
        actual=mp.fsum(row(j,B,c,w,d) for j in range(-9,10) if abs(j)>N)
        tail=2*C*mp.exp(-mp.pi*k*(N+1))/(1-mp.exp(-mp.pi*k))
        assert abs(actual)<=tail+mp.mpf('1e-48')
        checks["outer_tail"]+=1
    nl=4; ml=ceil(nl*float(abs(d)))+15
    outer=mp.fsum(row(j,B,c,w,d) for j in range(-nl,nl+1))
    double=mp.fsum(term(m,j,B,c,w) for m in range(-ml,ml+1)
                   for j in range(-nl,nl+1))
    assert abs(outer-double)<mp.mpf('1e-49')
    checks["fubini"]+=1
for a in [.2,.5,1.2,3.0]:
  for k in [.15,.4,2.0]:
    C=2/(1-exp(-pi*a))
    for N in range(6):
      S=2*sum(exp(-pi*k*n*n) for n in range(N+1,300))
      bound=2*exp(-pi*k*(N+1))/(1-exp(-pi*k))
      assert S<=bound+1e-15
      checks["outer_tail"]+=1
print("PASS",checks,"TOTAL",sum(checks.values()))
