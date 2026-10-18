"""Numerical periods of A*x^4+H2(t)*x^2+H4(t)=0.

A star of eight branch cuts lifts to a ribbon graph. Its twelve ramification
edges and four vertices give nine graph cycles; the intersection radical has
rank three. Symplectic reduction yields the six compact surface cycles.
These are floating-point diagnostics, not certified interval periods.
"""
import itertools
import numpy as np

PERMS = np.array(list(itertools.permutations(range(4))))


def match(previous, roots):
    costs = np.sum(abs(roots[PERMS]-previous)**2, axis=1)
    return roots[PERMS[np.argmin(costs)]]


def periods(A, H2, H4, order=384):
    H2, H4 = np.array(H2,complex), np.array(H4,complex)
    poly = lambda p,t: np.polynomial.polynomial.polyval(t,p)
    sq = np.polynomial.polynomial.polymul(H2,H2)
    G = np.pad(sq,(0,5-len(sq)))-4*A*H4
    branches = list(np.polynomial.polynomial.polyroots(H4))+list(np.polynomial.polynomial.polyroots(G))
    assert len(branches)==8
    # Improve the projective coordinate before integrating narrow cuts.
    pts=np.array(branches)
    def quality(values):
        return min(abs(a-b) for j,a in enumerate(values) for b in values[j+1:])/max(abs(values-values.mean()))
    best=(quality(pts),None)
    candidates=[pts.mean()]+[(a+b)/2 for j,a in enumerate(pts) for b in pts[j+1:]]
    for pole in candidates:
        if min(abs(pts-pole))<1e-12:continue
        images=1/(pts-pole);score=quality(images)
        if score>best[0]:best=(score,pole)
    if best[1] is not None:
        pole=best[1];images=1/(pts-pole)
        center=images.mean();scale=max(abs(images-center))
        numerator=np.array([pole*center+1,pole*scale]);denominator=np.array([center,scale])
        def transform(coeff,degree):
            out=np.zeros(degree+1,complex)
            for j,c in enumerate(coeff):
                term=np.polynomial.polynomial.polymul(np.polynomial.polynomial.polypow(numerator,j),
                                                     np.polynomial.polynomial.polypow(denominator,degree-j))
                out[:len(term)]+=c*term
            return out
        H2,H4=transform(H2,2),transform(H4,4)
        sq=np.polynomial.polynomial.polymul(H2,H2)
        G=np.pad(sq,(0,5-len(sq)))-4*A*H4
        branches=list(np.polynomial.polynomial.polyroots(H4))+list(np.polynomial.polynomial.polyroots(G))
    scale=max(1,max(abs(b) for b in branches))
    def angular_gap(base):
        angles=sorted(np.angle(b-base) for b in branches)
        return min(np.diff(angles))
    bases=[scale*1.9*np.exp(1j*(j+.173)*2*np.pi/64) for j in range(64)]
    base=max(bases,key=angular_gap)
    branches.sort(key=lambda b:np.angle(b-base))
    def roots(t):
        disc=np.sqrt(complex(poly(G,t)))
        r1=np.sqrt((-poly(H2,t)+disc)/(2*A))
        r2=np.sqrt((-poly(H2,t)-disc)/(2*A))
        return np.array([r1,-r1,r2,-r2])
    initial=roots(base)
    def advance(previous,t0,t1,depth=0):
        current=match(previous,roots(t1))
        separation=min(abs(a-b) for j,a in enumerate(previous) for b in previous[j+1:])
        if max(abs(current-previous))<separation/3 or depth>20:return current
        middle=(t0+t1)/2
        return advance(advance(previous,t0,middle,depth+1),middle,t1,depth+1)
    edges, integrals, monodromies=[],[],[]
    nodes,weights=np.polynomial.legendre.leggauss(order)
    nodes=(nodes+1)/2;weights=weights/2
    for idx,b in enumerate(branches):
        radius=min(abs(b-c) for c in branches if c!=b)/12
        near=b+(base-b)/abs(base-b)*radius
        path=list(np.linspace(base,near,160)[1:])
        theta=np.angle(near-b)
        path+=list(b+radius*np.exp(1j*np.linspace(theta,theta+2*np.pi,160)[1:]))
        path+=list(np.linspace(near,base,160)[1:])
        curr=initial.copy()
        last=base
        for point in path:
            curr=advance(curr,last,point);last=point
        perm=[int(np.argmin(abs(initial-r))) for r in curr]
        assert len(set(perm))==4 and all(perm[perm[j]]==j for j in range(4)),perm
        monodromies.append(perm)
        curr=initial.copy();integ=np.zeros((4,3),complex);last=base
        for node,weight in zip(nodes,weights):
            point=base+(b-base)*(1-(1-node)**2)
            dt=2*(b-base)*(1-node)
            curr=advance(curr,last,point);last=point
            denom=4*A*curr**3+2*poly(H2,point)*curr
            vals=np.column_stack((1/denom,point/denom,curr/denom))
            integ+=weight*dt*vals
        for j,k in enumerate(perm):
            if j<k:
                edges.append((j,k,idx));integrals.append(integ[j]-integ[k])
    assert len(edges)==12,len(edges)
    # Spanning-tree paths construct an integer basis of graph cycles.
    parents=list(range(4));tree=[];chords=[]
    def root(v):
        while parents[v]!=v:v=parents[v]
        return v
    for n,(a,b,idx) in enumerate(edges):
        if root(a)!=root(b):parents[root(a)]=root(b);tree.append(n)
        else:chords.append(n)
    assert len(tree)==3 and len(chords)==9
    cycles=[]
    for chord in chords:
        a,b,_=edges[chord]
        def dfs(v,target,visited):
            if v==target:return []
            for n in tree:
                aa,bb,_=edges[n]
                if v not in [aa,bb]:continue
                nxt=bb if aa==v else aa
                if nxt in visited:continue
                p=dfs(nxt,target,visited|{nxt})
                if p is not None:return [(n,1 if v==aa else -1)]+p
        flow=np.zeros(12,dtype=int);flow[chord]=1
        for n,sign in dfs(b,a,{b}):flow[n]=sign
        cycles.append(flow)
    C=np.array(cycles).T
    form=np.zeros((12,12),dtype=int)
    for v in range(4):
        incident=sorted((idx,n,1 if a==v else -1) for n,(a,b,idx) in enumerate(edges) if v in [a,b])
        for ii in range(len(incident)):
            for jj in range(ii+1,len(incident)):
                _,a,sa=incident[ii];_,b,sb=incident[jj]
                form[a,b]+=sa*sb;form[b,a]-=sa*sb
    J2=C.T@form@C
    assert np.all(J2%2==0)
    J=J2//2
    assert np.linalg.matrix_rank(J)==6
    remaining=[np.eye(9,dtype=int)[:,j] for j in range(9)]
    aa,bb=[],[]
    while True:
        pair=next(((i,j) for i in range(len(remaining)) for j in range(i+1,len(remaining))
                   if abs(remaining[i]@J@remaining[j])==1),None)
        if pair is None:break
        i,j=pair;a=remaining[i];b=remaining[j]*(a@J@remaining[j]);aa.append(a);bb.append(b)
        remaining=[v-(v@J@b)*a+(v@J@a)*b for n,v in enumerate(remaining) if n not in [i,j]]
    assert len(aa)==3
    period_graph=np.array(integrals).T@C
    Ap=period_graph@np.array(aa).T;Bp=period_graph@np.array(bb).T
    tau=np.linalg.solve(Ap,Bp)
    if np.trace(tau.imag)<0:tau=-tau;Bp=-Bp
    asym=np.max(abs(tau-tau.T));tau=(tau+tau.T)/2
    eig=np.linalg.eigvalsh(tau.imag)
    radical=max(np.max(abs(period_graph@v)) for v in remaining)
    return {'tau':tau,'A_periods':Ap,'B_periods':Bp,'symmetry_error':float(asym),
            'imaginary_eigenvalues':eig,'radical_period_residual':float(radical),
            'monodromies':monodromies,'intersection_matrix':J.tolist()}
