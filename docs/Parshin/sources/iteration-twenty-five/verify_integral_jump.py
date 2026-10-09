#!/usr/bin/env python3
"""Exact genus-three graph integrality and Rayleigh-jump tests.

The graph facts are exact rational/integer computations.  The assertion that
these graph invariants identify Neron groups or analytic torsion is a separate
geometric theorem, NOT established by this script.
"""
import json
import sys
from collections import Counter
from pathlib import Path
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

sys.path.insert(0, str(Path(__file__).resolve().parent))
from graph_core import enumerate_maximal, canonical, contract_subset, tree_sets, fundamental_cycles, Graph


def graph_trees_mass(G, lengths):
    return sum((sp.prod(lengths[e] for e in range(len(G.edges)) if e not in T) for T in tree_sets(G)), sp.Integer(0))


def cycle_matrix(G, lengths):
    B = fundamental_cycles(G)
    if G.r == 0:
        return sp.zeros(0, 0)
    return B * sp.diag(*map(sp.Integer, lengths)) * B.T


def expanded_unit_graph(G, lengths):
    E = []
    nv = G.n
    for (a, b), val in zip(G.edges, lengths):
        x = a
        for k in range(val):
            y = b if k == val - 1 else nv
            if k < val - 1:
                nv += 1
            E.append((x, y))
            x = y
    return nv, E


def spanning_trees_by_laplacian(nv, edges):
    if nv == 1:
        return sp.Integer(1)
    L = sp.zeros(nv)
    for u, v in edges:
        if u == v:
            continue
        L[u,u] += 1
        L[v,v] += 1
        L[u,v] -= 1
        L[v,u] -= 1
    return L[:nv-1,:nv-1].det(method='domain-ge')


def unit_current(G, lengths, u, v):
    nv = G.n
    assert 0 <= u < nv and 0 <= v < nv and u != v
    L = sp.zeros(nv)
    for (a,b),edge_len in zip(G.edges, lengths):
        if a == b:
            continue
        cond=sp.S.One / edge_len
        L[a,a]+=cond; L[b,b]+=cond
        L[a,b]-=cond; L[b,a]-=cond
    q=sp.zeros(nv-1, 1)
    if u < nv-1:q[u]+=1
    if v < nv-1:q[v]-=1
    p = L[:nv-1,:nv-1].inv()*q
    potential = list(p)+[sp.Integer(0)]
    j = [(potential[a]-potential[b])/w for (a,b),w in zip(G.edges,lengths)]
    E = sp.factor(sum(w*t**2 for w,t in zip(lengths,j)))
    return j,E


def verify_one(G):
    E=len(G.edges)
    n=[i+1 for i in range(E)]
    m=[2+(3*i)%4 for i in range(E)]
    d=[a+b for a,b in zip(n,m)]
    for weights in (n,m,d,[2*z for z in n]):
        p=graph_trees_mass(G,weights)
        Q=cycle_matrix(G,weights)
        assert (Q.det() if G.r else sp.Integer(1))==p
        nv,unit_edges=expanded_unit_graph(G,weights)
        spanning=spanning_trees_by_laplacian(nv,unit_edges)
        assert spanning==p, (G,p,spanning)
        S=sum(weights)
        assert p>=1
        if G.r:
            assert sp.factorial(G.r)*p <= S**G.r
        snf=smith_normal_form(Q,domain=sp.ZZ) if G.r else sp.zeros(0,0)
        invariant_factors=[abs(int(snf[k,k])) for k in range(G.r)]
        assert all(invariant_factors[k+1]%invariant_factors[k]==0 for k in range(G.r-1))
        assert sp.prod(invariant_factors)==p
    tests=0
    positive=0
    for u in range(G.n):
        for v in range(u+1,G.n):
            jn,En=unit_current(G,n,u,v)
            jm,Em=unit_current(G,m,u,v)
            jd,Ed=unit_current(G,d,u,v)
            jump=sp.factor(Ed-En-Em)
            variance=sp.factor(sum(n[i]*(jd[i]-jn[i])**2 + m[i]*(jd[i]-jm[i])**2 for i in range(E)))
            assert jump==variance
            assert jump>=0
            if jump>0:positive+=1
            tests+=1
            j2,E2=unit_current(G,[2*x for x in n],u,v)
            assert j2==jn and E2==2*En
    return {"vertices":G.n,"edges":E,"graph_cycle_rank":G.r,"resistance_charge_tests":tests,
            "strictly_positive_jump_tests":positive,"graph_component_orders":{"n":str(graph_trees_mass(G,n)),"m":str(graph_trees_mass(G,m))},
            "uniform_component_group_bound_passed":True}


def main():
    maximal=enumerate_maximal()
    assert len(maximal)==5
    classes={}
    for H in maximal:
        for mask in range(1<<len(H.edges)):
            S={i for i in range(len(H.edges)) if mask & (1<<i)}
            G=contract_subset(H,S)
            classes[canonical(G)]=G
    census=dict(sorted(Counter(len(G.edges) for G in classes.values()).items()))
    assert census=={0:1,1:2,2:5,3:9,4:12,5:8,6:5}
    results=[]
    for _,G in sorted(classes.items()):
        results.append(verify_one(G))
    k4=[G for G in maximal if len({tuple(sorted(e)) for e in G.edges})==6 and all(a!=b for a,b in G.edges)]
    assert len(k4)==1
    Q=cycle_matrix(k4[0],[1]*6)
    k4diag=[abs(int(smith_normal_form(Q,domain=sp.ZZ)[k,k])) for k in range(3)]
    assert k4diag==[1,4,4],k4diag
    total=sum(r['resistance_charge_tests'] for r in results)
    npositive=sum(r['strictly_positive_jump_tests'] for r in results)
    receipt={"method":"EXACT sympy rational/integer tests; RAYNAUD AND FALTINGS EXTERNAL",
       "genus":3,"maximal_types":len(maximal),"all_stable_types":len(classes),"singular_types":len(classes)-1,
       "edge_census":census,"graph_length_assignments_per_type":4,
       "tests_integral_component_formula":4*len(classes),
       "charge_jump_tests":total,"strictly_positive_jump_tests":npositive,
       "proportional_jump_zero_tests":total,"K4_smith_diagonal":k4diag,
       "all_passed":True,"examples":results}
    outfile=Path(__file__).with_name('verification.json')
    outfile.write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+"\n")
    print('PASS: 5 maximal graphs, 41 singular genus-3 types plus smooth.')
    print('PASS: integral cycle lattice determinant = subdivided graph tree count for',4*len(classes),'assignments.')
    print('PASS: Smith normal forms give exact finite discriminant group order.')
    print('PASS: K4 unit-weight discriminant group has Smith diagonal',k4diag)
    print('PASS: Thomson minimum jump equals nonnegative sum of weighted squared differences for',total,'charges.')
    print('PASS: strictly positive generic mixed-scale jumps',npositive,'/ ',total,'.')
    print('PASS: proportional scalings have identically zero jump on',total,'charge tests.')
    print('PASS: P(n) <= D^r/r! for r>=1 and D>0; Phi=1 when r=0.')
    print('RESTRICTION: tests do not certify actual Neron realization, Faltings asymptotic, or arithmetic Parshin bound.')
    print('RECEIPT:',outfile)

if __name__=='__main__':main()
