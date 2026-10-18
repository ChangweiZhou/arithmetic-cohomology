"""Standalone symbolic / numerical check of the mathematical theta identities.

NOT a Lean kernel check. Uses finite, positive-definite Gaussian matrices and
explicit genus-one Fourier sums for the non-separating normal term.
"""
import random
import math
import cmath
import sympy as s

A,D,K,X,N=s.symbols('A D K X N',real=True)
Q=A*X**2+2*A*D*X*N+(A*D**2+K)*N**2
assert s.expand(Q-(A*(X+D*N)**2+K*N**2))==0
random.seed(20261011)
for _ in range(500):
    a=random.uniform(.02,3)
    d=random.uniform(-3,3)
    k=random.uniform(.05,8)
    x=random.uniform(-5,5)
    n=random.randint(-12,12)
    q=a*x*x+2*a*d*x*n+(a*d*d+k)*n*n
    assert q>=k*n*n-1e-8
    assert math.isclose(math.exp(-math.pi*q),math.exp(-math.pi*a*(x+d*n)**2)*math.exp(-math.pi*k*n*n),rel_tol=1e-9,abs_tol=1e-14)

# Rectangular lattice truncation of the *separating* theta series.
for _ in range(100):
    y1,y2=(random.uniform(.5,4) for _ in range(2))
    z1,z2=(random.uniform(-1,1) for _ in range(2))
    finite=lambda y,z:sum(cmath.exp(-math.pi*y*j*j+2j*math.pi*j*z) for j in range(-8,9))
    t1,t2=finite(y1,z1),finite(y2,z2)
    double=sum(cmath.exp(-math.pi*(y1*j*j+y2*l*l)+2j*math.pi*(j*z1+l*z2)) for j in range(-8,9) for l in range(-8,9))
    assert abs(double-t1*t2)<1e-12

# Non-separating genus one, tau = exp(-T/2), t = T/(4*pi).
# Theorem 2.4 single-node right hand side is 0.5*log(4*pi/T).
import mpmath as mp
mp.mp.dps=65
rows=[]
for T in [20,40,80,160,320]:
    TT=mp.mpf(T); t=TT/(4*mp.pi)
    theta=1+2*mp.nsum(lambda n:mp.exp(-mp.pi*t*n*n), [1,mp.inf])
    norm2=mp.sqrt(t)*theta**2
    observed=-mp.log(norm2)
    paper_rhs=mp.log(4*mp.pi/TT)/2
    error=observed-paper_rhs
    upper=2*mp.exp(-mp.pi*t)/(1-mp.exp(-mp.pi*t))
    assert abs(theta-1)<=upper*(1+mp.mpf("1e-20"))
    assert abs(error)<2*upper*(1+mp.mpf("1e-20"))
    rows.append((T,float(observed),float(paper_rhs),float(error)))

# At separating nodes the theta and normalized theta norm tend to positive
# constants; a universal -0.5*log(T) term cannot hold for those nodes.
sep_theta_1=1+2*mp.nsum(lambda n:mp.exp(-mp.pi*n*n),[1,mp.inf])
assert sep_theta_1>1 and sep_theta_1<2
print('Symbolic: exact Schur complement / Gaussian factorization PASS')
print('Numerical: 500 non-separating Gaussian tests PASS')
print('Numerical: 100 separating finite-theta products PASS')
print('Rigorous series envelope formula checked numerically: genus-1 theta tail')
for t,obs,paper,err in rows:
    print(f'T={t:3d} -log||theta||^2={obs:+.10f} RHS={paper:+.10f} error={err:+.4e}')
print('Separating normalized theta at blockdiag(i,i) positive finite:',mp.nstr(sep_theta_1**4,12))