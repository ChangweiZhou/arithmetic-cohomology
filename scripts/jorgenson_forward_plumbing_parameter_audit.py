#!/usr/bin/env python3
"""Independent exact-model test; not Lean compilation or Fay's period theorem."""
import random
from mpmath import mp
import sympy as s
mp.dps=55
r=random.Random(140711)
T,c=s.symbols('T c', real=True, nonzero=True)
p=s.symbols('p', real=True, nonzero=True)
assert s.simplify((c + T/p) - (T/p)*(1+p*c/T)) == 0
check={'schur_factor':1,'real_log_2nd_order':0,'theta_model_bound':0,'leading_coefficient':0}
def th2(a,d,k,T,Breal,creal,wreal):
 B=mp.mpc(Breal,a); cross=mp.mpc(creal,a*d)
 kap=k+T/(4*mp.pi)
 w=mp.mpc(wreal,a*d*d+kap)
 Z=mp.fsum(mp.exp(mp.pi*1j*(m*m*B+2*m*n*cross+n*n*w))
             for n in range(-8,9) for m in range(-28,29))
 z0=mp.fsum(mp.exp(mp.pi*1j*m*m*B) for m in range(-28,29))
 return Z,z0,kap
for idx in range(160):
 a=mp.mpf(str(r.uniform(.8,2.8)))
 d=mp.mpf(str(r.uniform(-.4,.4)))
 k=mp.mpf(str(r.uniform(-1.,1.)))
 TT=mp.mpf(str(r.uniform(25,240)))
 u=4*mp.pi*k/TT
 assert abs(u)<.5
 kap=k+TT/(4*mp.pi)
 assert kap>0
 assert abs(mp.log(kap)+mp.log(4*mp.pi/TT)-mp.log(1+u))<mp.mpf('1e-48')
 E=u-mp.log(1+u)
 assert 0 <= E <= 2*u*u+mp.mpf('1e-48')
 check['real_log_2nd_order']+=1
 Z,z0,kap=th2(a,d,k,TT,mp.mpf('.31'),mp.mpf('.21'),mp.mpf('.15'))
 eps=4*mp.exp(-mp.pi*kap)/((1-mp.exp(-mp.pi*a))*(1-mp.exp(-3*mp.pi*kap)))
 assert abs(Z-z0)<=eps+mp.mpf('1e-48')
 assert 2*eps<=abs(z0)
 N=mp.sqrt(a*kap)*abs(Z)**2
 N0=mp.sqrt(a)*abs(z0)**2
 lhs=-mp.log(N)+mp.log(N0)-mp.log(4*mp.pi/TT)/2+mp.log(1+u)/2
 assert abs(lhs) <= 4*eps/abs(z0)+mp.mpf('1e-48')
 check['theta_model_bound']+=1
 lhs2=-mp.log(N)+mp.log(N0)-mp.log(4*mp.pi/TT)/2+u/2
 assert abs(lhs2)<=4*eps/abs(z0)+u*u+mp.mpf('1e-48')
 check['leading_coefficient']+=1
print('PASS',check, 'TOTAL',sum(check.values()))
