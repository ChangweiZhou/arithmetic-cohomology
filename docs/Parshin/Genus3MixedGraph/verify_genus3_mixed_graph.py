#!/usr/bin/env python3
"""Independent algebra and finite-Laplacian checks of a proposed mixed genus-3 cover graph.

This script certifies identities for the explicitly defined weighted finite graph.
It does not prove that the graph is realized by a geometric maximal 2-cover, or
prove Quillen/DRR identities. Run: python verify_genus3_mixed_graph.py
"""
from collections import Counter
from fractions import Fraction
import numpy as np
import sympy as sp

x, y = sp.symbols("x y", positive=True)

# The proposed cover: 8 A-vertices (genus 5), 16 B-vertices (genus 1).
# 32 loop edges of length x/2 and 64 bridge edges of length y.
dA = x/sp.Integer(256) + sp.Rational(31,576)*y + sp.Rational(3,64)*x*y/(x+4*y)
dB = x/sp.Integer(256) + sp.Rational(17,72)*y
R0 = x*(x+16*y)/(64*(x+4*y))
R1 = y*(11*x+38*y)/(32*(x+4*y))

# Ordered theta = sum_{v,w} K(v)K(w)r(v,w), K_A=24, K_B=4.
# Gram pseudoinverse calculation yields K^T G K=(1600/9)*y.
theta = sp.factor(2*256*(192*dA+64*dB)-2*sp.Rational(1600,9)*y)
# Standard edge integral of squared resistance derivative.
tau = sp.factor(
    (dA + 2*dB)/3 + sp.Rational(1,4)*64*(dA-dB)**2/y
    + sp.Rational(1,12)*(16*x*(1-R0/(x/2))**2+64*y*(1-R1/y)**2)
)
epsilon = sp.factor(sp.Rational(512,129)*tau + theta/sp.Integer(258))
base_epsilon = sp.Rational(2,9)*x + sp.Rational(5,3)*y
T = sp.factor(16*x+64*y+epsilon - 64*(x+y+base_epsilon))

assert sp.simplify(theta-128*(4*x*x+151*x*y+396*y*y)/(x+4*y)) == 0
assert sp.simplify(tau-(241*x*x+1312*x*y+2568*y*y)/(192*(x+4*y))) == 0
assert sp.simplify(epsilon-8*(337*x*x+4936*x*y+12072*y*y)/(387*(x+4*y))) == 0
assert sp.simplify(T+8*(891*x*x+4088*x*y+2856*y*y)/(129*(x+4*y))) == 0
assert sp.simplify(T+sp.Rational(1904,43)*(x+y)
                   +8*x*(177*x+518*y)/(129*(x+4*y))) == 0
assert sp.simplify(T+sp.Rational(2376,43)*x+sp.Rational(1904,43)*y
                   -1520*x*y/(129*(x+4*y))) == 0
assert sp.simplify(T.subs(y,0)+sp.Rational(2376,43)*x) == 0
assert sp.simplify(T.subs(x,0)+sp.Rational(1904,43)*y) == 0
assert sp.simplify(theta.subs(x,0)-12672*y) == 0
assert sp.simplify(tau.subs(x,0)-sp.Rational(107,32)*y) == 0
assert sp.simplify(theta.subs(y,0)-512*x) == 0
assert sp.simplify(tau.subs(y,0)-sp.Rational(241,192)*x) == 0

# Individual metrized RR comparison hypotheses; error terms O(1).
base_quillen = sp.Rational(11,108)*x + sp.Rational(2,9)*y
vertical_sum = -8*x
target_quillen = 13*base_quillen-(x+y)
root_sum = 63*base_quillen + vertical_sum/2
sector_quillen = base_quillen + root_sum
intrinsic_cover_quillen = 64*base_quillen+T/12
anomaly = sp.factor(intrinsic_cover_quillen-sector_quillen)
raw_cost = sp.factor(-target_quillen + sp.Rational(2,21)*root_sum)
corrected_cost = sp.factor(raw_cost - vertical_sum/21)
assert sp.simplify(anomaly+2*(117*x*x+992*x*y+2856*y*y)/(387*(x+4*y))) == 0
assert sp.simplify(raw_cost+(71*x+420*y)/756) == 0
assert sp.simplify(corrected_cost-(31*x-60*y)/108) == 0
assert sp.simplify(corrected_cost-(x+y-7*base_quillen)) == 0
assert corrected_cost.subs({x:2,y:1}) == sp.Rational(1,54)
assert corrected_cost.subs({x:2,y:2}) == -sp.Rational(29,54)

# Finite graph toric-character rank census. G = (F_2)^2_A x (F_2)^2_B x <tau> x <sigma>.
census=Counter()
for a in range(4):
    for b in range(4):
        for t in range(2):
            for sigma in range(2):
                trivial=(a==0 and b==0 and t==0 and sigma==0)
                c1=1+int(t==0)            # bridge regular, loop stabilizer <tau>
                c0=int(a==0 and t==0)+int(b==0)
                first_betti=c1-c0+int(trivial)
                census[(trivial,first_betti)]+=1
assert census == Counter({(False,0):9,(False,1):36,(False,2):18,(True,1):1})
assert sum(k*n for (triv,k),n in census.items() if not triv) == 72


def numerical_graph_check(xval, yval):
    n=24
    def av(s,u): return 4*s+u
    def bv(s,v): return 8+8*s+v
    edges=[]
    for u in range(4):
        edges.extend([(av(0,u),av(1,u),xval/2)]*8)
    for s in range(2):
        for u in range(4):
            for v in range(8):
                edges.append((av(s,u),bv(s,v),yval))
    assert len(edges)==96
    mat=np.zeros((n,n),dtype=float)
    for a,b,length in edges:
        c=1/length
        mat[a,a]+=c; mat[b,b]+=c
        mat[a,b]-=c; mat[b,a]-=c
    assert np.linalg.matrix_rank(mat)==23
    gram=np.linalg.pinv(mat,hermitian=True,rcond=1e-13)
    diag=np.diag(gram)
    resistance=diag[:,None]+diag[None,:]-2*gram
    K=np.array([24]*8+[4]*16)
    th=float(K@resistance@K)
    potential=resistance[:,0]
    ta=sum((potential[a]-potential[b])**2/length
           + length/3*(1-resistance[a,b]/length)**2 for a,b,length in edges)/4
    ep=(512/129)*ta+th/258
    de=16*xval+64*yval+ep-64*(xval+yval+float(base_epsilon.subs({x:xval,y:yval})))
    expected=[float(q.subs({x:xval,y:yval})) for q in (theta,tau,epsilon,T)]
    observed=[th,ta,ep,de]
    assert max(abs(a-b) for a,b in zip(expected,observed)) < 1e-8
    return observed

print('Weighted base genus:', 1+1+1)   # component genera plus one graph loop
print('Cover vertices=24, edges=96, first Betti=73, vertex-genus sum=56, genus=129')
print('Mixed theta =', theta)
print('Mixed tau =', tau)
print('Mixed epsilon =', epsilon)
print('Mixed T =', T)
print('Intrinsic-minus-sector anomaly coefficient =', anomaly)
print('Raw packet cost coefficient =', raw_cost)
print('Corrected packet cost coefficient =', corrected_cost)
print('Toric characters (trivial,rank) count =', dict(census))
for a,b in [(1,1),(2,1),(2,2),(2,3),(5,1),(1,10)]:
    result=numerical_graph_check(a,b)
    print(f'checked x={a}, y={b}: theta={result[0]:.9f}, tau={result[1]:.9f}, eps={result[2]:.9f}, T={result[3]:.9f}')
print('PASS: all symbolic identities, boundary limits, RR conversions, and six direct 24x24 Laplacian checks')
