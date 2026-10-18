#!/usr/bin/env python3
"""Mathematical consistency audit of Jorgenson Proposition 2.2 (printed p.12).
Exact symbolic verification; deterministic randomized comparisons. Not Lean verification.
"""
import math, random
import sympy as sp

a,d,k,r,s,t,T,c=sp.symbols('a d k r s t T c', real=True)
Y=sp.Matrix([[a,a*d],[a*d,a*d*d+k]])
Minv=sp.Matrix([[1/a+d*d/k,-d/k],[-d/k,1/k]])
assert sp.simplify(Y*Minv-sp.eye(2)) == sp.zeros(2)
assert sp.simplify(Minv*Y-sp.eye(2)) == sp.zeros(2)
assert sp.factor(Y.det()) == a*k
Yp=sp.Matrix([[a+r,a*d+s],[a*d+s,a*d*d+k+t]])
D=Yp.det()
Mp=sp.Matrix([[a*d*d+k+t,-a*d-s],[-a*d-s,a+r]]) / D
assert sp.simplify(Yp*Mp-sp.eye(2)) == sp.zeros(2)
assert sp.expand(D-a*k-(a*t+(a*d*d+k)*r-2*a*d*s+r*t-s*s)) == 0
assert sp.simplify((a+r)/D-1/k - (k*r-(D-a*k))/(k*D)) == 0
assert sp.simplify((T/(4*sp.pi)+c)*(4*sp.pi/T)/(1+4*sp.pi*c/T)-1)==0

rng=random.Random(20261011)
count={'model_inverse':0,'perturbed_inverse':0,'actual_bottom_enclosure':0,'source_rate_counterexample':0,'corollary_2_3':0}
for _ in range(300):
    av=rng.uniform(.15,7)
    dv=rng.uniform(-3,3)
    kv=rng.uniform(.5,10)
    Ya=[[av,av*dv],[av*dv,av*dv**2+kv]]
    Ma=[[1/av+dv**2/kv,-dv/kv],[-dv/kv,1/kv]]
    for i in (0,1):
        for j in (0,1):
            val=sum(Ya[i][z]*Ma[z][j] for z in (0,1))
            assert math.isclose(val, float(i==j),abs_tol=1e-11,rel_tol=2e-11)
    count['model_inverse']+=1

    margin=av*kv/(2*kv+av*(1+2*dv**2))
    delta=min(margin/60, av/60)
    rv,sv,tv=(rng.uniform(-delta,delta) for _ in range(3))
    det=(av+rv)*(av*dv**2+kv+tv)-(av*dv+sv)**2
    budget=(abs(av*tv)+abs((av*dv**2+kv)*rv)+
            abs(2*av*dv*sv)+abs(rv*tv)+sv*sv)
    assert 2*budget<=av*kv+1e-11
    m22=(av+rv)/det
    assert det>0
    assert 1/(3*kv)-1e-12<=m22<=3/kv+1e-12
    count['actual_bottom_enclosure']+=1
    Mp2=[[ (av*dv**2+kv+tv)/det,-(av*dv+sv)/det],
         [-(av*dv+sv)/det,(av+rv)/det]]
    Yp2=[[av+rv,av*dv+sv],[av*dv+sv,av*dv**2+kv+tv]]
    for i in (0,1):
        for j in (0,1):
            assert math.isclose(sum(Yp2[i][z]*Mp2[z][j] for z in (0,1)),float(i==j),abs_tol=1e-11,rel_tol=3e-11)
    count['perturbed_inverse']+=1

for Tval in (20,40,80,120,200,400):
    kap=Tval/(4*math.pi)+.7
    tauabs=math.exp(-Tval/2)
    bottom=1/kap
    assert bottom>tauabs
    assert bottom/tauabs>2
    count['source_rate_counterexample']+=1
    a0=1.7
    inverse_det=1/(a0*kap)
    reference=math.log(4*math.pi/Tval)-math.log(a0)
    # Exact logarithmic correction is -log(1+4*pi*c/T).
    exact=math.log(inverse_det)
    assert math.isclose(exact-reference,-math.log1p(4*math.pi*.7/Tval),abs_tol=1e-12)
    count['corollary_2_3']+=1

print('PASS',count, 'TOTAL',sum(count.values()))
print('T        |tau|         polarization M22     M22/|tau|')
for Tval in (20,40,80,160):
    kap=Tval/(4*math.pi)+.7
    print(f'{Tval:3d}   {math.exp(-Tval/2):.4e}        {1/kap:.6f}       {(1/kap)/math.exp(-Tval/2):.3e}')
