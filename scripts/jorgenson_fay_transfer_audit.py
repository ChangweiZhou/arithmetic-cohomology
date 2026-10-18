"""Independent analytic audit of model-to-actual theta and determinant transfer.
Not a Lean kernel check or a proof of geometric Fay's theorem.
"""
import random, math
import sympy as sp
import mpmath as mp
mp.mp.dps=55
rng=random.Random(20261011)
a,d,k,r,s,t=sp.symbols('a d k r s t', real=True)
D=(a+r)*(a*d*d+k+t)-(a*d+s)**2
idn=a*t+(a*d*d+k)*r-2*a*d*s+r*t-s*s
assert sp.expand(D-a*k-idn)==0

def theta(B,c,w,N=9,R=17):
    return mp.fsum(mp.exp(mp.pi*1j*(m*m*B+2*m*n*c+n*n*w)) for n in range(-N,N+1) for m in range(-R,R+1))

def Cgauss(a):
    return 2/(1-mp.exp(-mp.pi*a))

def moment(t):
    # Exact majorant replaced by upper envelope in the test.
    q=mp.exp(-mp.pi*t)
    return 4*q*(1+q)**2/(1-q)**4

checks={'det_identity':1,'budget':0,'theta':0,'det_log':0,'combined_metric':0,'entrywise_envelope':0}
worst={'theta':mp.mpf('0'),'combined_metric':mp.mpf('0')}
for i in range(90):
    aa=mp.mpf(str(rng.uniform(0.9,3)))
    dd=mp.mpf(str(rng.uniform(-.7,.7)))
    k0=mp.mpf(str(rng.uniform(-.8,.8)))
    T=mp.mpf(str(rng.uniform(65,145)))
    kk=k0+T/(4*mp.pi)
    lam=aa*kk/(2*kk+aa*(1+2*dd**2))
    delta=min(lam/5,mp.mpf(str(rng.uniform(0,0.0006))))
    def perturb():
        return mp.mpf(str(rng.uniform(0,.95)))*delta*mp.exp(mp.j*mp.mpf(str(rng.uniform(-math.pi,math.pi))))
    EB,Ec,Ew=(perturb(),perturb(),perturb())
    rr,ss,tt=(z.imag for z in (EB,Ec,Ew))
    Dmod=aa*kk
    Dactual=(aa+rr)*(aa*dd**2+kk+tt)-(aa*dd+ss)**2
    budget=abs(aa*tt)+abs((aa*dd**2+kk)*rr)+abs(2*aa*dd*ss)+abs(rr*tt)+ss**2
    envelope=delta*(aa*(1+abs(dd))**2+kk)+2*delta**2
    assert abs(Dactual-Dmod)<=budget+mp.mpf('1e-48')
    assert budget<=envelope+mp.mpf('1e-48')
    assert 2*budget < Dmod and Dactual>0
    eta=budget/Dmod
    checks['budget']+=1
    assert abs(mp.log(Dactual)-mp.log(Dmod))<=2*eta+mp.mpf('1e-48')
    checks['det_log']+=1
    B=mp.mpc('.17',aa)
    c=mp.mpc('.24',aa*dd)
    w=mp.mpc('.3',aa*dd**2+kk)
    zmod=theta(B,c,w)
    zact=theta(B+EB,c+Ec,w+Ew)
    z0=mp.fsum(mp.exp(mp.pi*1j*m*m*B) for m in range(-17,18))
    epsmod=2*Cgauss(aa)*mp.exp(-mp.pi*kk)/(1-mp.exp(-3*mp.pi*kk))
    epsvar=2*mp.pi*delta*moment(lam/2)
    eps=epsmod+epsvar
    assert abs(zact-z0)<=eps+mp.mpf('1e-45')
    worst['theta']=max(worst['theta'],abs(zact-z0)/eps)
    assert 2*eps<=abs(z0)
    checks['theta']+=1
    Nact=mp.sqrt(Dactual)*abs(zact)**2
    N0=mp.sqrt(aa)*abs(z0)**2
    u=4*mp.pi*k0/T
    assert abs(u)<=.5
    metricerr=abs(-mp.log(Nact)+mp.log(N0)-mp.log(4*mp.pi/T)/2+u/2)
    metricbudget=4*eps/abs(z0)+u*u+eta
    assert metricerr<=metricbudget+mp.mpf('1e-45')
    worst['combined_metric']=max(worst['combined_metric'],metricerr/metricbudget)
    checks['combined_metric']+=1
for j in range(500):
    aa=mp.mpf(str(rng.uniform(.25,10)))
    dd=mp.mpf(str(rng.uniform(-4,4)))
    kk=mp.mpf(str(rng.uniform(.12,30)))
    de=mp.mpf(str(rng.uniform(0,1)))
    rr=mp.mpf(str(rng.uniform(-1,1)))*de
    ss=mp.mpf(str(rng.uniform(-1,1)))*de
    tt=mp.mpf(str(rng.uniform(-1,1)))*de
    b=abs(aa*tt)+abs((aa*dd**2+kk)*rr)+abs(2*aa*dd*ss)+abs(rr*tt)+ss**2
    assert b<=de*(aa*(1+abs(dd))**2+kk)+2*de**2+mp.mpf('1e-42')
    checks['entrywise_envelope']+=1
print('PASS',checks, 'TOTAL',sum(checks.values()), 'worst ratios', {k:float(v) for k,v in worst.items()})
