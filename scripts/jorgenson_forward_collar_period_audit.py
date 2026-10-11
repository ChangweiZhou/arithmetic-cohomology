#!/usr/bin/env python3
"""Independent analytic check of genuine plumbing collar paths; not Lean verification."""
from __future__ import annotations
import random
import mpmath as mp
mp.mp.dps=70
rng = random.Random(20261011)
counts={"smooth_plumbing_transition":0,"chart_log_form":0,
        "crossing_period":0,"A_cycle":0,"regular_monomial":0,
        "annulus_membership":0,"monodromy":0}
for i in range(180):
    rho=mp.mpf(str(10**rng.uniform(-8,-2)))
    theta=mp.mpf(str(rng.uniform(-2.7,2.7)))
    tau=rho*mp.exp(mp.j*theta)
    eps=mp.mpf(str(rng.uniform(.15,.45)))
    assert rho < eps**2
    L0=mp.log(eps)
    L1=mp.log(tau)-mp.log(eps)
    delta=L1-L0
    z=lambda t: mp.exp(L0 + t*delta)
    w=lambda t: tau/z(t)
    t=mp.mpf(str(rng.uniform(0,1)))
    assert abs(z(t)*w(t)-tau)<mp.mpf('1e-65')
    assert abs(tau/w(t)-z(t))<mp.mpf('1e-65')
    counts['smooth_plumbing_transition']+=1
    assert abs(mp.diff(z,t)/z(t)+mp.diff(w,t)/w(t))<mp.mpf('1e-63')
    counts['chart_log_form']+=1
    radius=abs(z(t))
    assert rho/eps-mp.mpf('1e-60')<=radius<=eps+mp.mpf('1e-60')
    counts['annulus_membership']+=1
    assert abs(z(0)-eps)<mp.mpf('1e-65')
    assert abs(z(1)-tau/eps)<mp.mpf('1e-65')
    if i<50:
        integral=mp.quad(lambda u: mp.diff(z,u)/z(u),[0,1])
        assert abs(integral-(mp.log(tau)-2*mp.log(eps)))<mp.mpf('1e-58')
        counts['crossing_period']+=1
        A=lambda t:mp.exp(mp.log(eps)+2*mp.pi*mp.j*t)
        unit=mp.quad(lambda u:mp.diff(A,u)/A(u)/(2*mp.pi*mp.j),[0,1])
        assert abs(unit-1)<mp.mpf('1e-58')
        assert abs(A(0)-A(1))<mp.mpf('1e-58')
        counts['A_cycle']+=1
        k=i%5
        I=mp.quad(lambda u:z(u)**k*mp.diff(z,u),[0,1])
        expected=((tau/eps)**(k+1)-eps**(k+1))/(k+1)
        assert abs(I-expected)<mp.mpf('1e-58')
        counts['regular_monomial']+=1
    # Logarithmic branch shift L1 -> L1+2*pi*i, normalized crossing period shifts by 1.
    shift=(L1+2*mp.pi*mp.j-L0)/(2*mp.pi*mp.j)-delta/(2*mp.pi*mp.j)
    assert abs(shift-1)<mp.mpf('1e-62')
    counts['monodromy']+=1
print('PASS',counts,'TOTAL',sum(counts.values()))
