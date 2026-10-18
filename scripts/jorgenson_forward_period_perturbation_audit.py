#!/usr/bin/env python3
"""Independent Schur coercivity/theta perturbation audit; NOT Lean verification."""
import random
from math import pi,exp
import numpy as np
import mpmath as mp
mp.mp.dps=45
rng=random.Random(20261011)
count={'coercivity':0,'entrywise_error':0,'perturbed_positive':0,
       'theta_lipschitz':0,'determinant':0}
def M(q):
    P=(1+q)/(1-q); U=2*q/(1-q)**2; V=2*q*(1+q)/(1-q)**3
    return 2*V*P+2*U*U
for _ in range(200):
    a=rng.uniform(.6,3.0);d=rng.uniform(-1.5,1.5);k=rng.uniform(.5,3.0)
    lam=a*k/(2*k+a*(1+2*d*d))
    assert 0<lam and 2*lam<=a and (1+2*d*d)*lam<=k
    m,n=rng.randrange(-8,9),rng.randrange(-8,9)
    base=a*(m+d*n)**2+k*n*n
    assert base+1e-12>=lam*(m*m+n*n)
    count['coercivity']+=1
    delta=rng.uniform(0,lam/4)
    r,s,t=[rng.uniform(-delta,delta) for _j in range(3)]
    pert=r*m*m+2*s*m*n+t*n*n
    assert abs(pert)<=2*delta*(m*m+n*n)+1e-12
    count['entrywise_error']+=1
    assert base+pert+1e-12>=(lam/2)*(m*m+n*n)
    count['perturbed_positive']+=1
    B=complex(rng.uniform(-2,2),a);c=complex(rng.uniform(-2,2),a*d)
    w=complex(rng.uniform(-2,2),a*d*d+k)
    entries=[]
    for _j in range(3):
        theta=rng.uniform(-pi,pi);length=rng.uniform(0,delta)
        entries.append(length*complex(np.cos(theta),np.sin(theta)))
    db,dc,dw=entries
    old=0j;new=0j
    for x in range(-13,14):
        for y in range(-13,14):
            z0=mp.pi*1j*(x*x*B+2*x*y*c+y*y*w)
            z1=mp.pi*1j*(x*x*(B+db)+2*x*y*(c+dc)+y*y*(w+dw))
            old+=complex(mp.exp(z0));new+=complex(mp.exp(z1))
    assert abs(new-old)<=pi*delta*M(exp(-pi*lam/2))+1e-10
    count['theta_lipschitz']+=1
for _ in range(200):
    a=rng.uniform(.4,5);d=rng.uniform(-2,2);k=rng.uniform(.3,5)
    delta=rng.uniform(0,.02)
    r,s,t=[rng.uniform(-delta,delta) for _j in range(3)]
    determinant=(a+r)*(a*d*d+k+t)-(a*d+s)**2
    diff=determinant-a*k
    exact=a*t+(a*d*d+k)*r-2*a*d*s+r*t-s*s
    assert abs(diff-exact)<1e-12
    assert abs(diff)<=delta*(a*(1+abs(d))**2+k)+2*delta**2+1e-12
    count['determinant']+=1
print('PASS',count,'TOTAL',sum(count.values()))
