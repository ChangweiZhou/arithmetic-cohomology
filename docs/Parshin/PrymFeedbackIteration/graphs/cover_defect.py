import sympy as S
import json, itertools, random
from fractions import Fraction

def parity(x): return x.bit_count()%2

def span(gens):
    ans={0}
    for x in gens: ans|={y^x for y in ans}
    return ans

def cover_data(n,edges,q):
    # Edges (v,w,length); spanning tree first extracted by union-find.
    pa=list(range(n))
    def find(x):
        while pa[x]!=x: x=pa[x]
        return x
    tree=[]; chords=[]
    for i,(v,w,l) in enumerate(edges):
        if find(v)!=find(w):pa[find(v)]=find(w);tree.append(i)
        else:chords.append(i)
    assert len(tree)==n-1
    b=len(chords); genus=b+sum(q); dim=2*b+2*sum(q); d=2**dim
    assert genus==3 and d==64
    adj=[[]for _ in range(n)]
    for e in tree:
        v,w,l=edges[e];adj[v].append((w,e));adj[w].append((v,e))
    a=[0]*len(edges);vol=[0]*len(edges)
    for j,e in enumerate(chords):
        v,w,l=edges[e];a[e]=1<<j;vol[e]=1<<(b+j)
        def path(x,target,prev):
            if x==target:return []
            for z,f in adj[x]:
                if z!=prev:
                    p=path(z,target,x)
                    if p is not None:return [f]+p
            return None
        for f in path(v,w,-1):a[f]^=1<<j
    off=2*b;sv=[];dv=[];qtilde=[];val=[]
    for v in range(n):
        inc=[e for e,(x,y,l) in enumerate(edges) for z in (x,y) if z==v]
        generators=[a[e]for e in inc]+[1<<(off+j)for j in range(2*q[v])]
        off+=2*q[v];H=span(generators);sv.append(H);D=len(H);dv.append(D)
        vt=sum(D//(2 if a[e] else 1)for e in inc);val.append(vt)
        twice=D*(2*q[v]-2)+sum(D*(1-S.Rational(1,2 if a[e]else 1))for e in inc)
        qt=S.simplify((twice+2)/2);assert qt>=0 and qt.q==1;qtilde.append(int(qt))
    nv=sum(d//D for D in dv);ne=sum(d//(2 if x else 1)for x in a);btilde=ne-nv+1
    assert btilde+sum(d//D*Q for D,Q in zip(dv,qtilde))==129
    return dict(b=b,d=d,a=a,vol=vol,sv=sv,dv=dv,vertex_count=nv,edge_count=ne,graph_cycles=btilde,local_genera=qtilde)

def invariants(n,edges,q,exact=True):
    R=S.Rational if exact else float
    edges=[(v,w,S.sympify(l)if exact else float(l))for v,w,l in edges]
    lap=S.zeros(n)
    for v,w,l in edges:
        if v!=w:lap[v,v]+=1/l;lap[w,w]+=1/l;lap[v,w]-=1/l;lap[w,v]-=1/l
    # A symmetric, non-zero-row-sum Green kernel is sufficient for resistance.
    if n>1:
        inv=lap[:n-1,:n-1].inv();P=S.zeros(n);P[:n-1,:n-1]=inv
    else:P=S.zeros(1)
    def res(v,w):return P[v,v]+P[w,w]-2*P[v,w]
    deg=[sum(1 for x,y,l in edges for z in(x,y) if z==v)for v in range(n)]
    K=[deg[v]-2+2*q[v]for v in range(n)];g=sum(q)+len(edges)-n+1
    tau=sum((res(v,0)-res(w,0))**2/l+(l-res(v,w))**2/(3*l)for v,w,l in edges)/4
    theta=sum(K[v]*K[w]*res(v,w)for v in range(n)for w in range(n))
    eps=S.Rational(4*g-4,g)*tau+theta/(2*g)
    return dict(delta=sum(l for v,w,l in edges),tau=tau,theta=theta,epsilon=eps,K=K,res=res,lap=lap)

def evaluate(n,edges,q):
    edges=[(v,w,S.sympify(l))for v,w,l in edges]
    c=cover_data(n,edges,q);base=invariants(n,edges,q);d=c['d'];a=c['a'];vol=c['vol'];sv=c['sv'];G=129
    blocks={};F=[S.Integer(0)]*n;allowed={}
    for chi in range(1,d):
        V=[v for v in range(n)if all(not parity(chi & x)for x in sv[v])]
        if not V:continue
        idx={v:j for j,v in enumerate(V)};M=S.zeros(len(V))
        for e,(v,w,l)in enumerate(edges):
            sign=(-1)**parity(chi&vol[e])
            if v==w:
                if v in idx:M[idx[v],idx[v]]+=2*(1-sign)/l
            else:
                if v in idx:M[idx[v],idx[v]]+=1/l
                if w in idx:M[idx[w],idx[w]]+=1/l
                if v in idx and w in idx:M[idx[v],idx[w]]-=sign/l;M[idx[w],idx[v]]-=sign/l
        I=M.inv();blocks[chi]=(idx,I);allowed[chi]=V
        for v in V:F[v]+=I[idx[v],idx[v]]
    def kernel(chi,v,w):
        idx,I=blocks.get(chi,({},None))
        return I[idx[v],idx[w]]if v in idx and w in idx else S.Integer(0)
    re=[];tau1=0;tau2=0;y=0
    for e,(v,w,l)in enumerate(edges):
        slope=2 if a[e]else 1
        re_e=(base['res'](v,w)+F[v]+F[w]-2*sum((-1)**parity(chi&vol[e])*kernel(chi,v,w)for chi in blocks))/d
        re.append(S.factor(re_e))
        C=base['res'](v,y)-base['res'](w,y)+F[v]-F[w]
        H=sum((kernel(chi,v,y)-(-1)**parity(chi&vol[e])*kernel(chi,w,y))**2 for chi in blocks)
        tau1+=(C**2+4*H)/(4*d*l)
        tau2+=d*(l/slope-re_e)**2/(12*l)
    tau=S.factor(tau1+tau2)
    theta=S.factor(d*base['theta']+4*d*2*sum(base['K'][v]*F[v]for v in range(n)))
    eps=S.factor(S.Rational(512,129)*tau+theta/258)
    delta=sum(d*S.Rational(1,(2 if a[e]else 1)**2)*l for e,(v,w,l)in enumerate(edges))
    T=S.factor(delta+eps-d*(base['delta']+base['epsilon']))
    out={**{k:v for k,v in c.items()if k not in('sv','a','vol')},'base':{k:base[k]for k in('delta','tau','theta','epsilon')},'cover':dict(delta=delta,tau=tau,theta=theta,epsilon=eps),'T':T,'edge_resistances':re,'F':F}
    return out

def show(name,n,e,q):
    v=evaluate(n,e,q); print(name,json.dumps(v,default=str),flush=True);return v

if __name__=='__main__':
    show('separating',2,[(0,1,1)],[1,2])
    show('nonseparating',1,[(0,0,1)],[2])
    show('banana4',2,[(0,1,1)]*4,[0,0])
    show('banana3',2,[(0,1,1)]*3,[1,0])
    show('K4',4,[(0,1,1),(0,2,1),(0,3,1),(1,2,1),(1,3,1),(2,3,1)],[0]*4)
    show('rose3',1,[(0,0,1)]*3,[0])
    show('rose2',1,[(0,0,1)]*2,[1])
