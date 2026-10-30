#!/usr/bin/env python3
"""Exact matrix certificates and numerical tests for graph theta lifting.

No Lean verification or interval arithmetic is claimed. Matrix identities,
spanning-tree minors and counts are checked with exact SymPy rational arithmetic.
Theta values use floating-point summation with Gaussian-tail estimates based on
numerically computed eigenvalues; these are corroboration, not proof certificates.

Requirements: Python 3.10+, sympy, numpy, mpmath.
Run: python graph_theta_checks.py --output graph_theta_results.json
"""
from __future__ import annotations
import argparse, itertools, json, math
from pathlib import Path
import numpy as np
import sympy as sp
import mpmath as mp

mp.mp.dps = 45

def matrices(nv: int, edges: list[tuple[int,int]], lengths: list[str]):
    if nv < 1 or len(edges) != len(lengths):
        raise ValueError('Invalid graph data')
    ls = [sp.Rational(s) for s in lengths]
    if any(x <= 0 for x in ls):
        raise ValueError('Lengths must be positive')
    A = sp.zeros(nv - 1, len(edges))
    for j, (u,v) in enumerate(edges):
        if not 0 <= u < nv or not 0 <= v < nv:
            raise ValueError('Invalid vertex')
        if u < nv-1: A[u,j] -= 1
        if v < nv-1: A[v,j] += 1
    r = nv - 1
    if A.rank() != r:
        raise ValueError('Graph must be connected')
    D = sp.diag(*ls)
    L = A * D.inv() * A.T
    Q = L.inv() if r else sp.zeros(0)
    trees = []
    for ids in itertools.combinations(range(len(edges)), r):
        AT = A[:, list(ids)]
        d = AT.det()
        assert d in (0, 1, -1), ('Incidence minor not unimodular', d)
        if d:
            wt = sp.sympify(sp.prod(1/ls[i] for i in ids))
            trees.append((ids, wt))
    assert trees
    T, wmax = max(trees, key=lambda z: z[1])
    AT = A[:, list(T)]
    ATinv = AT.inv() if r else sp.zeros(0)
    S = sp.zeros(len(edges),r)
    for j,idx in enumerate(T):
        for k in range(r): S[idx,k] = ATinv[j,k]
    assert A*S == sp.eye(r)
    R = S.T*D*S
    C = [j for j in range(len(edges)) if j not in T]
    K = sp.zeros(len(edges),len(C))
    for j,idx in enumerate(C):
        K[idx,j] = 1
        correction = -ATinv*A[:,idx]
        for k,ti in enumerate(T): K[ti,j] = correction[k]
    assert A*K == sp.zeros(r,len(C))
    G = K.T*D*K
    # [kernel basis | integral tree splitting] is an integral basis of edge chains.
    assert abs(K.row_join(S).det()) == 1
    weighted = sum((w for _,w in trees), sp.Integer(0))
    assert sp.simplify(L.det()-weighted) == 0
    ratio = sp.simplify(R.det()/Q.det()) if r else sp.Integer(1)
    assert sp.simplify(ratio-weighted/wmax) == 0, (nv, edges, ls, T, ratio, weighted, wmax, R, Q)
    assert 1 <= ratio <= len(trees)
    assert sp.simplify(D.det()-G.det()*Q.det()) == 0
    return {'A':A,'D':D,'Q':Q,'G':G,'R':R,'tree':T,'tree_count':len(trees),
            'ratio':ratio, 'lengths':ls, 'weighted_sum':weighted}

def theta(G: sp.Matrix, t: float, tol: float=1e-11):
    d = G.rows
    if d == 0: return 1.0, 0.0, 0
    B = np.array(G.tolist(), dtype=float)
    ev = float(np.linalg.eigvalsh(B)[0])*(1-1e-10)
    if ev <= 0: raise ArithmeticError('Non-positive numerical eigenvalue')
    a = math.pi*t*ev
    # 1D total Gaussian <= 1 + integral_R Gaussian.
    s = 1 + math.sqrt(math.pi/a)
    M = 1
    while d*s**(d-1)*math.sqrt(math.pi/a)*math.erfc(math.sqrt(a)*M) > tol:
        M += 1
    count = (2*M+1)**d
    if count > 3_000_000:
        raise RuntimeError(f'Theta cube too large: {count}')
    total = 0.0
    chunk = []
    for z in itertools.product(range(-M,M+1),repeat=d):
        chunk.append(z)
        if len(chunk)==20000:
            Z=np.array(chunk,dtype=float)
            total += float(np.exp(-math.pi*t*np.einsum('bi,ij,bj->b',Z,B,Z)).sum())
            chunk=[]
    if chunk:
        Z=np.array(chunk,dtype=float)
        total += float(np.exp(-math.pi*t*np.einsum('bi,ij,bj->b',Z,B,Z)).sum())
    tail=d*s**(d-1)*math.sqrt(math.pi/a)*math.erfc(math.sqrt(a)*M)
    return total,tail,count

def theta1(a: float):
    if a < 1: return theta1(1/a)/math.sqrt(a)
    return float(mp.jtheta(3,0,mp.exp(-mp.pi*a)))

def main(out: Path):
    graphs=[
      ('tree',4,[(0,1),(1,2),(1,3)]),
      ('parallel2',2,[(0,1),(0,1)]),
      ('triangle',3,[(0,1),(1,2),(2,0)]),
      ('triangle_bridge',4,[(0,1),(1,2),(2,0),(2,3)]),
      ('theta3',2,[(0,1),(0,1),(0,1)]),
      ('K4',4,list(itertools.combinations(range(4),2))),
      ('one_vertex_loops',1,[(0,0),(0,0)]),
    ]
    profiles=[['1'],['1/3','2','5/2','3/4','7/3','4/3'],
              ['1/1000','1000','3','7','2/5','11']]
    exact=[]; numerical=[]
    for name,nv,edges in graphs:
        for p,profile in enumerate(profiles):
            lengths=[profile[j%len(profile)] for j in range(len(edges))]
            data=matrices(nv,edges,lengths)
            exact.append({'graph':name,'lengths':lengths,'tree':list(data['tree']),
                          'tree_count':data['tree_count'],
                          'determinant_ratio':str(data['ratio']),
                          'weighted_tree_sum':str(data['weighted_sum']),
                          'exact_assertions_passed':True})
            if p==2: continue  # extreme ratios tested exactly, not by large theta cubes
            for t in [0.5,1.0,2.0]:
                tn,tailn,nn=theta(data['G'],t)
                tw,tailw,nw=theta(data['Q'],t)
                te=math.prod(theta1(t*float(l)) for l in data['lengths'])
                beta=math.log(tn)+math.log(tw)-math.log(te)
                bound=0.5*math.log(float(data['ratio']))
                eps=tailn/max(tn,1)+tailw/max(tw,1)+1e-9
                assert beta >= -eps, (name,p,t,beta)
                assert beta <= bound+eps, (name,p,t,beta,bound)
                numerical.append({'graph':name,'profile':p,'t':t,'beta':beta,
                       'weighted_tree_bound':bound,
                       'combinatorial_bound':0.5*math.log(data['tree_count']),
                       'theta_tail_estimate_N':tailn,'theta_tail_estimate_W':tailw,
                       'enumerated_vectors':nn+nw,'passed':True})
    # The q_n counterexample does not have unimodular incidence coefficients.
    primitive=[]
    for n in [1,2,10,100]:
        a=sp.Matrix([[1,n]])
        Q=(a*a.T).inv()
        ratio=sp.simplify(1/Q.det())
        assert ratio == 1+n*n
        primitive.append({'n':n,'determinant_ratio':str(ratio)})
    # Subdivision with zero charge at the new vertex: two edge flows must agree.
    l1,l2,z=sp.symbols('l1 l2 z',positive=True)
    assert sp.expand(l1*z*z+l2*z*z-(l1+l2)*z*z)==0
    result={'status':'Exact rational matrix checks; numerical theta checks are not interval/Lean certificates',
            'exact_case_count':len(exact),'numerical_case_count':len(numerical),
            'exact_cases':exact,'numerical_cases':numerical,
            'primitive_quotient_controls':primitive,
            'subdivision_zero_charge_identity':True}
    out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({'exact_cases':len(exact),'numerical_cases':len(numerical),'all_passed':True,'output':str(out)}))

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path,default=Path(__file__).with_name('graph_theta_results.json'))
    args=parser.parse_args(); main(args.output)