#!/usr/bin/env python3
"""Exact symbolic checks for iteration XXXIV. No geometric claim is inferred from a CAS."""
import sympy as S
from fractions import Fraction
T,s,z,X,Y,Z,W,v,eta,y,r,xi = S.symbols('t s z X Y Z W v eta y r xi')
Q=X*Z-Y**2
G=X**4+Y**4+Z**4

def cheb(j):
    seq=[S.Integer(1), T]
    for _ in range(j): seq.append(S.expand(T*seq[-1]-seq[-2]))
    return seq

for j in [1,2,3,4,5]:
    cs=cheb(j)
    n=S.expand(1+cs[j]*cs[j+1]); b=T-1
    degree=2*j+1
    A=S.cancel((s**degree*n.subs(T,1/s)))
    assert S.expand(A).subs(s,0)==1
    f=S.expand(n*Q**2-G-b*X**2*Z**2)
    F_s=S.expand(A*Q**2-s**(2*j)*(1-s)*X**2*Z**2-s**(2*j+1)*G)
    assert S.expand(F_s.subs(s,1/T)*T**degree-f)==0
    H_s=A*W**2-(1-s)*X**2*Z**2-s*G
    assert S.cancel(H_s.subs(W,Q/s**j)/s-f.subs(T,1/s))==0
    # The special rational components are W=+-XZ on Q=0.
    assert S.expand(H_s.subs(s,0)- (W-X*Z)*(W+X*Z))==0
    # Elliptic chart: s=z^4, Y=zv, W=z^2 eta, X=Y^2+s^j W, Z=1.
    elliptic=S.cancel((H_s.subs({s:z**4, Y:z*v,W:z**2*eta,Z:1,X:z**2*v**2+z**(4*j+2)*eta}))/z**4)
    assert S.expand(elliptic).subs(z,0)==eta**2-v**4-1
    # Jacobian of the weighted complete intersection in affine chart Z=1.
    Haff=A*W**2-(1-s)*X**2-s*(X**4+Y**4+1)
    J=S.diff(Haff,W)+s**j*S.diff(Haff,X)
    J_tail=S.expand(J.subs({s:z**4,W:z**2*eta,X:z**2*v**2+z**(4*j+2)*eta,Y:z*v}))
    assert S.expand(J_tail/z**2).subs(z,0)==2*eta
    # On the overlap with a rational bridge, use (y,v,r), z=y*v,
    # x=y^2*(1+z^(4j)*r), w=y^2*r; the strict transform is smooth over z=y*v.
    zz=y*xi
    ss=zz**4
    xx=y**2*(1+ss**j*r)
    rr=S.cancel(Haff.subs({s:ss, X:xx, Y:y, W:y**2*r})/y**4)
    assert S.expand(rr).subs({y:0,xi:0})==r**2-1
    assert S.diff(S.expand(rr),r).subs({y:0,xi:0,r:1})==2
    assert S.diff(S.expand(rr),r).subs({y:0,xi:0,r:-1})==-2
    # Compare the original plane derivative with the weighted Jacobian.
    ft_aff=f.subs(Z,1)
    fts=S.diff(ft_aff,X).subs(T,1/s)
    weighted_j=J.subs(W,(X-Y**2)/s**j)
    assert S.factor(fts-weighted_j/s**(j+1))==0
    # exponent of Hodge line comparison under s=z^4
    exponent=(4*j+3)+(4*j+4)+(4*j+3)
    assert exponent==12*j+10
    assert S.Rational(exponent,4)==3*j+S.Rational(5,2)
    print(f'j={j} n-degree={degree} Hodge pole z^{-exponent} ; lambda@infty={S.Rational(exponent,4)} ; elliptic tail=eta^2-v^4-1')

# Original j=1 full Ciani discriminant degree: finite 47, modulo-graph expansion.
t=S.symbols('t')
n=t**3-t+1;b=t-1
A=n-b-2;C=n-b+2;H=n-1;P=(b-1)*n-b+2;M=(b+3)*n-b-2
assert S.expand(P-(t*t-t-1)**2)==0
assert S.expand(M-(t*t+t-1)**2)==0
F=S.expand(2*A.as_poly(t).degree() + 2*C.as_poly(t).degree()+H.as_poly(t).degree()+4*P.as_poly(t).degree()+4*M.as_poly(t).degree())
assert F==47
# Semistable model over z and its graph:
# two genus-one tails E with 2 infinity points; two rational bridges, four ordinary nodes xy=z;
# contracting each rational bridge fuses pairs of edges xy=z into thickness-two nodes.
g=1+1+(4-4+1)
assert g==3
edge_z=[2,2]
normalized=[Fraction(e,4) for e in edge_z]
assert normalized==[Fraction(1,2), Fraction(1,2)]
D=sum(normalized)
a,b0=map(S.Rational,normalized)
eps=S.Rational(2,9)*(a+b0)+S.Rational(4,3)*a*b0/(a+b0)
assert eps==S.Rational(5,9)
assert D+eps==S.Rational(14,9)
lam=S.Rational(22,4)
finite_boundary=47
delta_infty=D
kappa=12*lam-finite_boundary-delta_infty
hyper=9*lam-finite_boundary-delta_infty
hodge_slope=lam
arch_delt_slope=D+eps
W_slope=12*hodge_slope-finite_boundary-arch_delt_slope
horikawa_phi=-arch_delt_slope+S.Rational(2,3)*(2*finite_boundary-18*0 if False else 5)
# Real chi norm = t^-5 (log t)^9; Phi = -delta-2/3 log chi.
phi=S.Rational(-14,9)+S.Rational(10,3)
assert (lam,D,eps,kappa,hyper,W_slope,phi)==(S.Rational(11,2),1,S.Rational(5,9),18,S.Rational(3,2),S.Rational(157,9),S.Rational(16,9))
assert W_slope-3*finite_boundary==S.Rational(4,3)*(0-2*finite_boundary)+phi
assert 18*lam == 2*finite_boundary+5
assert S.Rational(157,9)-3*S.Rational(14,9)==S.Rational(115,9)
threshold=(W_slope-3*arch_delt_slope)/3
assert threshold==S.Rational(115,27)
print('finite boundary degree',finite_boundary)
print('stable banana normalized edges',normalized,'graph epsilon',eps,'graph delta',D)
print('lambda degree at infinity',lam,'kappa total',kappa,'hyperelliptic class intersection',hyper)
print('arithmetic conditional slopes: hF',hodge_slope,'deltaF',arch_delt_slope,'W',W_slope,'Phi',phi)
print('necessary reduced-conductor threshold for coefficient 3:',threshold)
print('PASS exact symbolic checks; geometric semistable blowup and analytic theorems require mathematical argument/citations')
