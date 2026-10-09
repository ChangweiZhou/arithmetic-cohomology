#!/usr/bin/env python3
"""Exploratory exact rational epsilon superadditivity diagnostic (not external published theorem)."""
from pathlib import Path
import sys
from itertools import product
import json
sys.path.insert(0,str(Path(__file__).resolve().parent))
import sympy as s
from graph_core import enumerate_maximal, canonical, contract_subset, grounded_resistance

def eps(G,ns):
    ns=tuple(map(s.Rational,ns))
    n=G.n
    Rs={(i,j):grounded_resistance(G,ns,i,j) for i in range(n) for j in range(i+1,n)}
    def R(i,j):return s.Integer(0) if i==j else Rs[(min(i,j),max(i,j))]
    K=[2*g-2+sum((u==v)+(w==v) for u,w in G.edges) for v,g in enumerate(G.genera)]
    assert sum(K)==4
    theta=sum((2*K[i]*K[j]*R(i,j) for i in range(n) for j in range(i+1,n)),s.Integer(0))
    tau=s.Integer(0)
    for (u,v),length in zip(G.edges,ns):
        q=1-R(u,v)/length
        tau+=(R(v,0)-R(u,0))**2/length+length*q**2/3
    tau=s.factor(tau/4)
    return s.factor(s.Rational(8,3)*tau+s.Rational(1,6)*theta)

def main():
    gs={}
    for top in enumerate_maximal():
        for mask in range(1<<len(top.edges)):
            g=contract_subset(top,{i for i in range(len(top.edges)) if mask & (1<<i)})
            gs[canonical(g)]=g
    negative=[];zero=[];positive=[]; sample_tests=0
    for key,g in gs.items():
        if not g.edges: continue
        for seed in range(8):
            n=[1+((i+3*seed)%7) for i in range(len(g.edges))]
            m=[1+((3*i+2*seed+1)%8) for i in range(len(g.edges))]
            x=eps(g,n); y=eps(g,m); z=eps(g,[a+b for a,b in zip(n,m)])
            d=s.factor(z-x-y)
            sample_tests+=1
            if d<0:negative.append((g,d,x,y,z))
            elif d==0:zero.append((g,d,x,y,z))
            else:positive.append((g,d,x,y,z))
    print('EPSILON jump:',sample_tests,'exact samples; negative',len(negative),'positive',len(positive),'zero',len(zero))
    for g,d,*_ in negative[:6]:print('NEG',g,d)
    for g,d,*_ in positive[:6]:print('POS',g,d)
    print('K4 equal epsilon',[(eps(g,[1]*len(g.edges))) for g in enumerate_maximal() if len(set(g.edges))==6 and not any(a==b for a,b in g.edges)])
    Path(__file__).with_name('epsilon_diagnostic.json').write_text(json.dumps({
       'nature':'FINITE EXACT RATIONAL SAMPLES ONLY: NOT A CONCAVITY THEOREM',
       'stable_singular_types':len(gs)-1,'length_vector_pairs':sample_tests,
       'positive':len(positive),'zero':len(zero),'negative':len(negative),
       'proposed_target':'epsilon_Gamma(a+b)>=epsilon_Gamma(a)+epsilon_Gamma(b) on every genus-three stable graph',
       'proof_status':'OPEN'
       },indent=2)+'\n')
if __name__=='__main__':main()
