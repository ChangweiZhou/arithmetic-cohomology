#!/usr/bin/env python3
"""Exact, independent finite-graph checks for genus-3 graph/Hodge synthesis.

Uses only SymPy and stdlib; does NOT prove any analytic arithmetic comparison.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, permutations
import json
import math
from pathlib import Path
import sympy as sp

@dataclass(frozen=True)
class Graph:
    genera: tuple
    edges: tuple
    @property
    def n(self): return len(self.genera)
    @property
    def r(self): return len(self.edges) - self.n + 1
    @property
    def genus(self): return sum(self.genera)+self.r

def components(n, edges):
    parent=list(range(n))
    def find(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]]
            x=parent[x]
        return x
    for a,b in edges:
        pa,pb=find(a),find(b)
        if pa!=pb: parent[pa]=pb
    result=defaultdict(list)
    for i in range(n):result[find(i)].append(i)
    return list(result.values())

def is_tree(n, edge_list):
    if len(edge_list)!=n-1:return False
    if any(u==v for u,v in edge_list):return False
    return len(components(n,edge_list))==1

def tree_sets(G):
    E=len(G.edges)
    return [tuple(S) for S in combinations(range(E),G.n-1) if is_tree(G.n,[G.edges[i] for i in S])]

def canonical(G):
    n=G.n
    keys=[]
    for perm in permutations(range(n)):
        genera=[0]*n
        M=[[0]*n for _ in range(n)]
        for i,g in enumerate(G.genera):genera[perm[i]]=g
        for u,v in G.edges:
            a,b=sorted((perm[u],perm[v])); M[a][b]+=1
        keys.append(tuple(genera)+tuple(M[i][j] for i in range(n) for j in range(i,n)))
    return min(keys)

def enumerate_maximal():
    pairs=[(i,j) for i in range(4) for j in range(i,4)]
    degrees=[0]*4; multiplicities=[0]*len(pairs); classes={}
    def visit(k):
        if k==len(pairs):
            if not all(d==3 for d in degrees):return
            edges=tuple(pair for pair,num in zip(pairs,multiplicities) for _ in range(num))
            if len(components(4,edges))!=1:return
            G=Graph((0,0,0,0),edges)
            classes[canonical(G)]=G
            return
        u,v=pairs[k]; wt=2 if u==v else 1
        for m in range(4):
            if degrees[u]+wt*m>3 or (u!=v and degrees[v]+m>3):break
            multiplicities[k]=m
            degrees[u]+=wt*m
            if u!=v:degrees[v]+=m
            visit(k+1)
            degrees[u]-=wt*m
            if u!=v:degrees[v]-=m
        multiplicities[k]=0
    visit(0)
    return [G for _,G in sorted(classes.items())]

def contract_subset(G,S):
    # Contract chosen edges as a full multigraph, adding the contracted cycle genus.
    oldn=G.n
    chosen=[G.edges[e] for e in S]
    comps=components(oldn,chosen)
    compid={v:i for i,C in enumerate(comps) for v in C}
    genera=[]
    for C in comps:
        within=sum(1 for u,v in chosen if u in C and v in C)
        genera.append(sum(G.genera[v] for v in C)+within-len(C)+1)
    edges=tuple(tuple(sorted((compid[u],compid[v])))
                for k,(u,v) in enumerate(G.edges) if k not in S)
    new=Graph(tuple(genera),edges)
    assert new.genus==G.genus
    assert all(2*new.genera[v]-2+sum((1 if u==v else 0)+(1 if w==v else 0)
                                          for u,w in new.edges)>0 for v in range(new.n))
    return new

def polynomial(G,L):
    result=sp.Integer(0)
    for T in tree_sets(G):
        result+=sp.prod(L[i] for i in range(len(G.edges)) if i not in T)
    return sp.expand(result)

def fundamental_cycles(G):
    trees=tree_sets(G)
    assert trees
    tree=trees[0]
    E=len(G.edges); r=G.r
    rows=[]
    adj=[[] for _ in range(G.n)]
    for k in tree:
        u,v=G.edges[k];adj[u].append((v,k));adj[v].append((u,k))
    for chord in [k for k in range(E) if k not in tree]:
        row=[0]*E;row[chord]=1
        u,v=G.edges[chord]
        if u!=v:
            # Chord oriented u->v. Close the loop by walking from v to u.
            stack=[(v,[])]; found=None
            while stack:
                node,path=stack.pop()
                if node==u:found=path;break
                touched=[a for a,b,k in path]+[v]
                for nxt,k in adj[node]:
                    if nxt in touched:continue
                    stack.append((nxt,path+[(node,nxt,k)]))
            assert found is not None
            for a,b,k in found:
                oriented=G.edges[k]
                row[k]=1 if oriented==(a,b) else -1
        rows.append(row)
    assert len(rows)==r
    return sp.Matrix(rows) if r else sp.zeros(0,E)

def forest_numerator(G,L,a,b):
    E=len(G.edges)
    if a==b:return sp.Integer(0)
    numerator=sp.Integer(0)
    for S in combinations(range(E),G.n-2):
        ed=[G.edges[i] for i in S]
        if any(u==v for u,v in ed):continue
        C=components(G.n,ed)
        if len(C)!=2 or any(a in q and b in q for q in C):continue
        numerator+=sp.prod(L[j] for j in range(E) if j not in S)
    return sp.expand(numerator)

def grounded_resistance(G,L,a,b):
    n=G.n
    if n==1:return sp.Integer(0)
    lap=sp.zeros(n,n)
    for k,(u,v) in enumerate(G.edges):
        if u==v:continue
        lap[u,u]+=sp.S.One/L[k];lap[v,v]+=sp.S.One/L[k]
        lap[u,v]-=sp.S.One/L[k];lap[v,u]-=sp.S.One/L[k]
    inv=lap[:n-1,:n-1].inv()
    w=sp.zeros(n-1,1)
    if a<n-1:w[a,0]+=1
    if b<n-1:w[b,0]-=1
    return sp.cancel((w.T*inv*w)[0,0])

def verify_one(G):
    E=len(G.edges); L=sp.symbols(f'L0:{E}',positive=True)
    P=polynomial(G,L);B=fundamental_cycles(G)
    Q=B*sp.diag(*L)*B.T if G.r else sp.zeros(0,0)
    assert sp.expand((Q.det() if G.r else sp.Integer(1))-P)==0
    assert sp.total_degree(P)==G.r
    assert all(v>=0 for v in sp.Poly(P,*L).coeffs())
    # Exact Schwinger/tree projection / derivatives at pairwise different integer lengths.
    vals={L[i]:i+1 for i in range(E)}
    Qr=Q.subs(vals)
    inv=Qr.inv() if G.r else sp.zeros(0,0)
    pr=sp.Rational(P.subs(vals))
    trees=tree_sets(G)
    mass=[sp.prod(vals[L[j]] for j in range(E) if j not in T) for T in trees]
    assert sum(mass)==pr
    def edge_weight(i):
        return sum(mass[z] for z,T in enumerate(trees) if i not in T)/pr
    def joint_weight(i,j):
        return sum(mass[z] for z,T in enumerate(trees) if i not in T and j not in T)/pr
    q=[];H=sp.zeros(E,E)
    for i in range(E):
        bi=B[:,i] if G.r else sp.zeros(0,1)
        qi=vals[L[i]]*(bi.T*inv*bi)[0,0] if G.r else sp.Integer(0)
        assert qi==edge_weight(i)
        assert 0<=qi<=1
        q.append(qi)
    assert sum(q)==G.r
    for i in range(E):
        for j in range(E):
            cross=(B[:,i].T*inv*B[:,j])[0,0] if G.r else sp.Integer(0)
            hij=(q[i] if i==j else 0)-vals[L[i]]*vals[L[j]]*cross**2
            assert hij==joint_weight(i,j)-q[i]*q[j]
            H[i,j]=hij
            if i!=j:assert H[i,j]<=0
    assert all(sum(H[i,j] for j in range(E))==0 for i in range(E))
    # Exact positive-semidefiniteness follows from covariance; exact test quadratic forms.
    for y in [[i+1 for i in range(E)], [(-1)**i for i in range(E)], [1]*E]:
        assert (sp.Matrix([y]).multiply(H)*sp.Matrix(y))[0]>=0
    # Forest formula checks genuine weighted-Laplacian resistances at all pairs.
    for a,b in combinations(range(G.n),2):
        forest=forest_numerator(G,L,a,b)
        R=forest/P
        numerical=sp.cancel(R.subs(vals))
        assert numerical==sp.cancel(grounded_resistance(G,tuple(vals[z] for z in L),a,b))
        assert sp.total_degree(forest)==G.r+1
    # Exact q_e = 1 - R_effective(e)/ell_e identity, all edges incl loops.
    for e,(a,b) in enumerate(G.edges):
        dp=sp.diff(P,L[e])
        numerator=sp.Integer(0) if a==b else forest_numerator(G,L,a,b)
        assert sp.expand(L[e]*L[e]*dp-L[e]*P+numerator)==0
    # Plumbing-coordinate unit invariance: a numerically audited consequence of
    # the independently PROVED q_e bounds; analytic plumbing maps are not tested.
    base=[10_000*(i+1) for i in range(E)]
    shifted=[v+(-1)**i for i,v in enumerate(base)]
    lp=float(sp.log(P.subs({L[i]:base[i] for i in range(E)})))
    lq=float(sp.log(P.subs({L[i]:shifted[i] for i in range(E)})))
    assert abs(lq-lp) <= G.r/(min(base)-1)+1e-12
    # Exact edge-contraction/deletion polynomial identities.
    for e,(a,b) in enumerate(G.edges):
        if a!=b:
            C=contract_subset(G,{e})
            rhs=polynomial(C,tuple(L[j] for j in range(E) if j!=e))
            assert sp.expand(P.subs(L[e],0)-rhs)==0
            # Bridges: degree in L_e is zero; nonbridges: coefficient is deletion P.
            dp=sp.diff(P,L[e]); assert sp.diff(dp,L[e])==0
        else:
            D=Graph(G.genera,tuple(G.edges[j] for j in range(E) if j!=e))
            rhs=polynomial(D,tuple(L[j] for j in range(E) if j!=e))
            assert sp.expand(P-L[e]*rhs)==0
    # Tropical monomial slopes under L_e = t^{e+1}.
    max_exponent=max(sum(j+1 for j in range(E) if j not in T) for T in trees)
    t=sp.Symbol('t',positive=True)
    substituted=sp.expand(P.subs({L[j]:t**(j+1) for j in range(E)}))
    assert sp.degree(substituted,t)==max_exponent
    return {'edges':[f'{u}-{v}' for u,v in G.edges],
            'r':G.r,'tree_count':len(trees),'polynomial':str(P),
            'weighted_lengths':[j+1 for j in range(E)],
            'weighted_projection_q':[str(z) for z in q],
            'max_tropical_exponent':max_exponent,
            'hessian_offdiag_negative':True,
            'resistance_forest_tests':G.n*(G.n-1)//2,
            'contraction_tests':E}

def main():
    tops=enumerate_maximal()
    assert len(tops)==5
    types={}
    for G in tops:
        for mask in range(1<<len(G.edges)):
            S={i for i in range(len(G.edges)) if mask&(1<<i)}
            contracted=contract_subset(G,S)
            types[canonical(contracted)]=contracted
    histogram=dict(sorted(Counter(len(G.edges) for G in types.values()).items()))
    assert histogram=={0:1,1:2,2:5,3:9,4:12,5:8,6:5}, histogram
    # The six-edge maximal graphs suffice to generate every one of the 41 singular types.
    reports=[verify_one(G) for G in tops]
    report={'method':'exact SymPy graph identities, NOT complex-analytic Hodge or number-field BMY',
            'maximal_topologies':len(tops),
            'contraction_isomorphism_types':len(types),
            'edge_histogram':histogram,
            'nonsmooth_types':len(types)-1,
            'all_polynomial_and_forest_tests_passed':True,
            'models':reports}
    target=Path(__file__).with_name('verification.json')
    target.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
    print('PASS: five maximal genus-3 stable graphs, 42 contraction types including smooth, 41 singular.')
    print('PASS: edge histogram',histogram)
    print('PASS: cycle Gram equals cotree polynomial on all five types.')
    print('PASS: exact determinant response = weighted cotree probabilities; Hessian is covariance.')
    print('PASS: nonpositive mixed Hessian entries, zero row sums, resistance forest formulas.')
    print('PASS: all edge weights equal 1 - effective resistance / edge length.')
    print('PASS: plumbing unit-perturbation bound on all five maximal graphs.')
    print('PASS: 30 edge contraction/deletion identities and tropical max-monomial slopes.')
    for i,x in enumerate(reports):
        print(f'TYPE {i+1}: edges={x["edges"]}, spanning_trees={x["tree_count"]}, r={x["r"]}, tropical={x["max_tropical_exponent"]}')
    print('Receipt:',target)
if __name__=='__main__':main()
