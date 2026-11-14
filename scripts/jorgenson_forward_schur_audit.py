#!/usr/bin/env python3
"""Standalone Schur/theta audit. Tests are NOT Lean kernel verification."""
import math, cmath, itertools
import numpy as np
import sympy as sp
rng=np.random.default_rng(20261011)
a,e,f,d1,d2,m1,m2,n,k=sp.symbols("a e f d1 d2 m1 m2 n k",real=True)
A=sp.Matrix([[a,e],[e,f]]); d=sp.Matrix([d1,d2]); m=sp.Matrix([m1,m2])
b=A*d; t=k+(d.T*A*d)[0]
expr=(m.T*A*m)[0]+2*n*(m.T*b)[0]+t*n*n
shift=((m+n*d).T*A*(m+n*d))[0]+k*n*n
assert sp.expand(expr-shift)==0
def lat(g,R):
    return itertools.product(range(-R,R+1),repeat=g)
def C(g,lam):
    q=math.exp(-math.pi*lam/4)
    return ((1+q)/(1-q))**g
def theta(B,R=3):
    g=len(B)
    return sum(cmath.exp(math.pi*1j*complex(z@B@z))
               for x in lat(g,R) for z in [np.asarray(x,float)])
def theta_full(B,b,t,R=3,N=2):
    total=0j
    for xx in lat(len(B),R):
        z=np.asarray(xx,float)
        for j in range(-N,N+1):
            total+=cmath.exp(math.pi*1j*(complex(z@B@z)+2*j*(z@b)+t*j*j))
    return total
count=0
for g in (1,2,3):
  for _ in range(60):
    M=rng.normal(size=(g,g)); A=M.T@M+rng.uniform(.9,2.4)*np.eye(g)
    lam=float(np.linalg.eigvalsh(A)[0]); b=rng.uniform(-1,1,size=g)
    d=np.linalg.solve(A,b); kap=float(rng.uniform(.8,4))
    t=kap+float(b@d); x=rng.integers(-3,4,size=g).astype(float)
    j=int(rng.integers(-4,5)); Q=float(x@A@x+2*j*(b@x)+t*j*j)
    assert math.isclose(Q,float((x+j*d)@A@(x+j*d)+kap*j*j),
                        abs_tol=3e-11,rel_tol=1e-11)
    assert Q>=kap*j*j-3e-11
    u=rng.uniform(-4,4,size=g); cent=np.rint(-u).astype(int)
    val=sum(math.exp(-math.pi*(z@A@z))
            for zz in lat(g,4)
            for z in [np.asarray(zz,float)+cent+u])
    assert val<=C(g,lam)+1e-11
    X=rng.normal(size=(g,g)); X=(X+X.T)/2
    B=X+1j*A; off=rng.uniform(-1,1,size=g)+1j*b
    w=complex(float(rng.uniform(-1,1)),t)
    theta0=theta(B)
    q=math.exp(-math.pi*kap)
    assert abs(theta_full(B,off,w)-theta0)<=2*C(g,lam)*q/(1-q)+5e-11
    L=rng.normal(size=(g,g)); L=(L+L.T)/2
    delta_matrix=.001*(L+.4j*np.eye(g))
    B2=B+delta_matrix
    delta=np.max(abs(delta_matrix))
    lam0=min(float(np.linalg.eigvalsh(B.imag)[0]),
             float(np.linalg.eigvalsh(B2.imag)[0]))
    v=math.exp(-math.pi*lam0)
    Sv=g*2*v*(1+v)/(1-v)**3*((1+v)/(1-v))**(g-1)
    assert abs(theta(B2)-theta0)<=math.pi*g*delta*Sv+5e-11
    count+=1
a0=1.3; b0=.23; c0=.36
base=theta(np.array([[1j*a0]]),10)
base_log=math.log(math.sqrt(a0)*abs(base)**2)
rows=[]
for T in [20,40,80,160]:
    kap=T/(4*math.pi)+c0
    th=theta_full(np.array([[1j*a0]]),np.array([1j*b0]),
                  1j*(kap+b0*b0/a0),9,3)
    lhs=-math.log(math.sqrt(a0*kap)*abs(th)**2)
    rhs=.5*math.log(4*math.pi/T)-base_log
    rows.append([T,lhs,rhs,lhs-rhs])
assert abs(rows[-1][-1])<abs(rows[0][-1])
print("PASS symbolic arbitrary symmetric 2x2 Schur")
print("PASS",count,"SPD Schur; shifted lattice; complex Fourier-Jacobi; transverse stability, each")
for r in rows: print("T=%3d error=%+.6g"%(r[0],r[-1]))
