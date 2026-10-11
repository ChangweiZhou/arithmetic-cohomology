#!/usr/bin/env python3
"""Arithmetic audit of Tate's actual genus-one zero-characteristic theta family.
Not a Lean compiler or proof of the quotient construction.
"""
import mpmath as mp
import sympy as sp
import random
mp.mp.dps = 75
z = sp.symbols('z')
X = z/(1-z)**2
Y = z**2/(1-z)**3
assert sp.factor(Y**2+X*Y-X**3) == 0
assert sp.factor(Y/(X+Y)-z) == 0
assert sp.diff(sp.Symbol('y')**2 + sp.Symbol('x')*sp.Symbol('y') - sp.Symbol('x')**3,sp.Symbol('x')).subs({'x':0,'y':0}) == 0
assert sp.diff(sp.Symbol('y')**2 + sp.Symbol('x')*sp.Symbol('y') - sp.Symbol('x')**3,sp.Symbol('y')).subs({'x':0,'y':0}) == 0
rng = random.Random(20261011)
checks={"theta_tail":0,"metric_remainder":0,"tate_period":0,"theta_nonzero":0}
worst = mp.mpf('0')
for k in range(200):
    T = mp.mpf(str(rng.uniform(4*float(mp.log(5))+.001,80)))
    q = mp.exp(-T/2)
    Omega = 1j*T/(4*mp.pi)
    r = mp.sqrt(q)
    # Explicit period identity of the Tate uniformization
    assert abs(mp.exp(2*mp.pi*1j*Omega)-q)<mp.mpf('1e-67')
    checks['tate_period']+=1
    theta=mp.fsum(mp.exp(mp.pi*1j*n*n*Omega) for n in range(-36,37))
    err=2*r/(1-r)
    assert abs(theta-1)<=err+mp.mpf('1e-65')
    checks['theta_tail']+=1
    assert abs(theta)>mp.mpf('.5')
    checks['theta_nonzero']+=1
    norm=mp.sqrt(T/(4*mp.pi))*abs(theta)**2
    logerr=abs(-mp.log(norm)-mp.log(4*mp.pi/T)/2)
    assert logerr<=8*r/(1-r)+mp.mpf('1e-65')
    worst=max(worst,logerr/(8*r/(1-r)))
    checks['metric_remainder']+=1
print('PASS',checks,'TOTAL',sum(checks.values()),'worst error/bound',mp.nstr(worst,16))
