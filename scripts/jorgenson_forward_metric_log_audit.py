#!/usr/bin/env python3
"""Independent high-precision audit for theta log normalization; not Lean compilation."""
import random
import mpmath as mp
mp.mp.dps = 58
rng = random.Random(20261011)
checks={'theta_error':0,'log_metric':0,'scalar_log':0,'plumbing_first_correction':0}
for j in range(120):
    a=mp.mpf(str(rng.uniform(.45,2.9)))
    k=mp.mpf(str(rng.uniform(1.5,4.6)))
    d=mp.mpf(str(rng.uniform(-1.7,1.7)))
    B=mp.mpc(str(rng.uniform(-.49,.49)),a)
    c=mp.mpc(str(rng.uniform(-.49,.49)),a*d)
    w=mp.mpc(str(rng.uniform(-.49,.49)),a*d*d+k)
    theta0=mp.fsum(mp.exp(mp.pi*1j*m*m*B) for m in range(-18,19))
    theta2=mp.fsum(mp.exp(mp.pi*1j*(m*m*B+2*m*n*c+n*n*w))
         for n in range(-8,9)
         for m in range(int(mp.nint(-n*d))-18,int(mp.nint(-n*d))+19))
    e=4*mp.exp(-mp.pi*k)/((1-mp.exp(-mp.pi*a))*(1-mp.exp(-3*mp.pi*k)))
    assert abs(theta2-theta0)<=e+mp.mpf('1e-49')
    checks['theta_error']+=1
    assert 2*e<=abs(theta0)
    N=mp.sqrt(a*k)*abs(theta2)**2
    N0=mp.sqrt(a)*abs(theta0)**2
    assert abs(-mp.log(N)+mp.log(N0)+mp.log(k)/2)<=4*e/abs(theta0)+mp.mpf('1e-49')
    checks['log_metric']+=1
for j in range(180):
    y=mp.mpf(str(rng.uniform(.01,50)))
    e=mp.mpf(str(rng.uniform(0,.5)))*y
    x=y+mp.mpf(str(rng.uniform(-1,1)))*e
    assert abs(mp.log(x)-mp.log(y))<=2*e/y+mp.mpf('1e-49')
    checks['scalar_log']+=1
a=mp.mpf('1.1');d=mp.mpf('.23');c_star=mp.mpf('.36')
B=1j*a;c=1j*a*d
theta0=mp.fsum(mp.exp(mp.pi*1j*m*m*B) for m in range(-18,19))
N0=mp.sqrt(a)*abs(theta0)**2
for T in (20,40,80,160):
    k=mp.mpf(T)/(4*mp.pi)+c_star
    w=1j*(a*d*d+k)
    theta2=mp.fsum(mp.exp(mp.pi*1j*(m*m*B+2*m*n*c+n*n*w))
          for n in range(-9,10) for m in range(-18,19))
    norm2=mp.sqrt(a*k)*abs(theta2)**2
    lhs=-mp.log(norm2)
    rhs=mp.log(4*mp.pi/T)/2-mp.log(N0)-2*mp.pi*c_star/T
    assert abs(lhs-rhs)<=6/T**2+6*mp.exp(-T/4)
    checks['plumbing_first_correction']+=1
print('PASS',checks,'TOTAL',sum(checks.values()))
