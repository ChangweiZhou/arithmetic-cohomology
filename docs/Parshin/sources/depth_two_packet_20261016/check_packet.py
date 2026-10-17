#!/usr/bin/env python3
"""Exact finite checks for a degree-64 cusp-avoiding kernel packet.

All arrays are small integral arrays; no floating-point linear algebra is used.
The geometric interpretation is proved separately in RESEARCH_NOTE.md.
Requires Python 3, NumPy and SymPy. Run from any working directory.
"""
from __future__ import annotations
from pathlib import Path
from itertools import combinations, product
from math import gcd
import json
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

ROOT = Path(__file__).resolve().parent
checks: list[str] = []
def check(label: str, assertion: bool) -> None:
    if not bool(assertion):
        raise AssertionError(label)
    checks.append(label)

def binary_rref(rows: np.ndarray) -> tuple[np.ndarray, tuple[int, ...]]:
    a = rows.copy() % 2
    row = 0
    pivots: list[int] = []
    for col in range(a.shape[1]):
        idx = next((j for j in range(row, len(a)) if a[j, col]), None)
        if idx is None:
            continue
        a[[row, idx]] = a[[idx, row]]
        for j in range(len(a)):
            if j != row and a[j, col]:
                a[j] ^= a[row]
        pivots.append(col)
        row += 1
        if row == len(a):
            break
    return a, tuple(pivots)

J = np.zeros((6, 6), dtype=np.int64)
for j in range(3):
    J[2*j, 2*j+1] = 1
    J[2*j+1, 2*j] = -1
E = np.eye(6, dtype=np.int64)
U = np.column_stack((E[:,0], 2*E[:,1]+E[:,2]))
W = np.column_stack((E[:,0]+2*E[:,3], E[:,2], E[:,4], E[:,5]))
check('constant elliptic lattice has polarization degree two',
      np.array_equal(U.T @ J @ U, np.array([[0,2],[-2,0]])))
check('orthogonal lattice is orthogonal to U', not np.any(U.T @ J @ W))
check('orthogonal lattice has type (2,1)',
      np.array_equal(W.T @ J @ W, np.array([[0,-2,0,0],[2,0,0,0],[0,0,0,1],[0,0,-1,0]])))

vectors2 = np.array([[(v >> j) & 1 for j in range(6)] for v in range(64)], dtype=np.int64)
binary: dict[bytes, tuple[np.ndarray, tuple[int,...]]] = {}
for inds in combinations(range(1,64),3):
    a = vectors2[list(inds)]
    if np.any(a @ J @ a.T % 2):
        continue
    r,p = binary_rref(a)
    if len(p) == 3:
        binary[r.tobytes()] = (r,p)
bases = sorted(binary.values(), key=lambda t: tuple(t[0].flat))
check('135 binary Lagrangians, by full basis enumeration',len(bases)==135)
Blist=[]; Plist=[]; base_id=[]; lift_counts=[]
for idx,(a,piv) in enumerate(bases):
    nc=[j for j in range(6) if j not in piv]
    before=len(Blist)
    for bits in product(range(2), repeat=9):
        lift=a.copy()
        lift[:,nc]+=2*np.array(bits,dtype=np.int64).reshape(3,3)
        if np.any(lift@J@lift.T % 4):
            continue
        Blist.append(lift);Plist.append(piv);base_id.append(idx)
    lift_counts.append(len(Blist)-before)
B=np.array(Blist);piv=np.array(Plist);base_id=np.array(base_id)
check('exactly 64 free isotropic lifts over each binary kernel',set(lift_counts)=={64})
check('8640 distinct free Lagrangians over Z/4',len(B)==8640 and len({x.tobytes()for x in B})==8640)
check('all lifted pairings vanish modulo four',not np.any(B@J@B.transpose(0,2,1)%4))
check('every lifted basis has an identity pivot minor',
      np.all(np.take_along_axis(B,piv[:,None,:],axis=2)==np.eye(3,dtype=np.int64)))

def membership(v: np.ndarray, inds: np.ndarray | None = None) -> np.ndarray:
    """Membership of one ambient vector in each RREF kernel."""
    b=B if inds is None else B[inds]
    pp=piv if inds is None else piv[inds]
    coeff=np.take_along_axis(np.broadcast_to(v%4,(len(b),6)),pp,axis=1)
    return np.all((coeff[:,None,:]@b)[:,0,:]%4==v%4,axis=1)

uvec=np.array(list(product(range(4),repeat=2)),dtype=np.int64)@U.T%4
u_count=sum((membership(v).astype(np.int64)for v in uvec),np.zeros(len(B),dtype=np.int64))
planes=[];plane_projectors=[]
for a,b,c,d in product(range(4),repeat=4):
    x=W@np.array([a,b,1,0]);y=W@np.array([c,d,0,1]);e=int(x@J@y)%4
    check_unused=(e%2==1)
    if not check_unused: raise AssertionError('nonunimodular graph')
    xx=x%4; yy=y*e%4
    P=(np.outer(xx,J@yy)-np.outer(yy,J@xx))%4
    if not np.array_equal(P@P%4,P): raise AssertionError('not a projector')
    planes.append(np.column_stack([xx,yy]));plane_projectors.append(P)
check('256 graph planes, each symplectic and in U-perp',
      len(planes)==256 and all(not np.any(U.T@J@x%4) for x in planes))

# Kernel splits along a plane iff its plane projector preserves the kernel.
split_count=np.zeros(len(B),dtype=np.int64)
for P in plane_projectors:
    c=B@P.T%4
    coeff=np.take_along_axis(c,piv[:,None,:],axis=2)
    split_count+=np.all(coeff@B%4==c,axis=(1,2))
blind=np.flatnonzero(split_count==0)
packet=np.flatnonzero((split_count==0)&(u_count==2))
check('648 free kernels fail all 256 inherited plane-splitting tests',len(blind)==648)
check('576 of those have intersection of order two with E[4]',len(packet)==576)

# Independent set-membership check of the stronger <=2 plane intersection condition.
max_intersection=np.zeros(len(packet),dtype=int)
for plane in planes:
    pts=np.array(list(product(range(4),repeat=2)))@plane.T%4
    count=sum((membership(v,packet).astype(int)for v in pts),np.zeros(len(packet),dtype=int))
    max_intersection=np.maximum(max_intersection,count)
check('all 576 packet kernels intersect every graph plane in at most two points',
      np.all(max_intersection<=2))

# Explicit member; verify with plain Python set arithmetic as an independent control.
Kstar=np.array([[0,1,0,0,0,0],[0,0,1,0,2,0],[0,0,0,2,0,1]],dtype=int)
kset={tuple(sum(c[j]*int(Kstar[j,i])for j in range(3))%4 for i in range(6))
      for c in product(range(4),repeat=3)}
uset={tuple(int(a)for a in row)for row in uvec}
check('explicit kernel has 64 elements and intersects U in {0,2e2}',
      len(kset)==64 and kset&uset=={(0,0,0,0,0,0),(0,0,2,0,0,0)})
for plane in planes:
    pset={tuple((a*int(plane[i,0])+b*int(plane[i,1]))%4 for i in range(6))
          for a,b in product(range(4),repeat=2)}
    if len(kset&pset)>2:raise AssertionError('explicit plane intersection')
check('explicit member passes all 256 direct subgroup-intersection tests',True)

# First-step classification: 36 kernels meeting the binary elliptic plane in a line.
I2={0,1,4,5}
one_line=[]
for idx,(r,_)in enumerate(bases):
    vals={sum((int(v[j])%2)<<j for j in range(6))for v in
          np.array(list(product(range(2),repeat=3)))@r%2}
    if len(vals&I2)==2:one_line.append(idx)
lifts_in_packet={idx:int(sum(base_id[packet]==idx))for idx in range(135)}
check('packet projects onto precisely the 36 line-intersection first kernels',
      set(np.unique(base_id[packet]))==set(one_line) and len(one_line)==36)
check('sixteen packet lifts over each of those 36 first kernels',
      all(lifts_in_packet[j]==16 for j in one_line))

# Independent finite CM-screen. Any principal elliptic line in the j=0 isotypic
# surface has a shortest vector with 2(a^2-ab+b^2)+c^2+cd+d^2 <=4. Enumerate its
# rational CM lines, saturate their integer bases, and compute induced degrees.
R=np.array([[0,1,0,0],[-1,1,0,0],[0,0,0,-1],[0,0,1,1]],dtype=np.int64)
cm_lines={}; cm_split=np.zeros(len(B),dtype=bool)
for v in product(range(-3,4),repeat=4):
    a,b,c,d=v;n=2*(a*a-a*b+b*b)+c*c+c*d+d*d
    if not 0<n<=4:continue
    x=np.array(v); y=R@x
    mm=[int(x[i]*y[j]-x[j]*y[i])for i,j in combinations(range(4),2)]
    gg=gcd(*mm);key=tuple(t//gg for t in mm)
    if next(t for t in key if t)!=abs(next(t for t in key if t)):key=tuple(-t for t in key)
    if key in cm_lines:continue
    extra=[x,y]
    for a,b in product(range(gg),repeat=2):
        v=a*x+b*y
        if np.all(v%gg==0):extra.append(v//gg)
    h=np.array(hermite_normal_form(sp.Matrix(np.array(extra).T)).tolist(),dtype=int)
    minors=[int(h[i,0]*h[j,1]-h[j,0]*h[i,1])for i,j in combinations(range(4),2)]
    if gcd(*minors)!=1:raise AssertionError('unsaturated CM line')
    t=np.array(list(product(range(4),repeat=2)))@h.T
    pts=np.column_stack([t[:,0],np.zeros(16,int),t[:,1],2*t[:,0],t[:,2],t[:,3]])%4
    cnt=sum((membership(v).astype(int)for v in pts),np.zeros(len(B),int))
    if np.any((4*n)%(gg*cnt)):raise AssertionError('nonintegral polarization degree')
    deg=4*n//(gg*cnt)
    cm_split|=deg==1
    cm_lines[key]={'basis':h.tolist(),'degree_before':n//gg,
                   'minimum_packet_degree':int(min(deg[packet]))}
check('eight potentially principal short CM lines',len(cm_lines)==8)
check('no packet quotient contains a principal j=0-isotypic elliptic factor',not np.any(cm_split[packet]))
check('36 of the broader 648 blind kernels have an explicit principal CM factor',int(sum(cm_split[blind]))==36)
check('constant j=1728 factor has induced degree four throughout packet',np.all(8//u_count[packet]==4))
check('Eisenstein norm is even only for elements divisible by two',
      all(((a*a+a*b+b*b)%2==0)==(a==0 and b==0)for a,b in product(range(2),repeat=2)))

# Recompute the source normalization's elliptic quotient invariants.
beta,x=sp.symbols('beta x');rel=beta**2-2*beta-2
def reduce_beta(e):
    n,d=map(sp.expand,sp.fraction(sp.cancel(e)))
    return sp.rem(sp.rem(n,rel,beta)*sp.invert(sp.rem(d,rel,beta),rel,beta),rel,beta)
a=8*beta;b=sp.Integer(4);c=sp.Rational(2,3)*(beta-2);d=sp.Rational(2,27)*(3-beta)
cubic=a*x**3+b*x**2+c*x+d
j1=reduce_beta(256*(b*b-3*a*c)**3/(a*a*sp.discriminant(cubic,x)))
ii=c*c-3*b*d;jj=9*b*c*d-27*a*d*d-2*c**3
j2=reduce_beta(6912*ii**3/(4*ii**3-jj**2))
check('source genus-two quotient j invariants are 1728 and zero',j1==1728 and j2==0)
sextic_disc=reduce_beta(sp.discriminant(a*x**6+b*x**4+c*x*x+d,x))
check('source cusp normalization is geometrically smooth',sp.gcd(sp.together(sextic_disc),rel)==1)

# Local order-six model on one tail. This is a module control, not the actual
# global monodromy tuple. The packet itself avoids needing a chosen lift tuple.
g=E.copy();g[4:,4:]=np.array([[0,-1],[1,1]])
check('local cusp matrix symplectic, fixes U, and has order six',
      np.array_equal(g.T@J@g,J) and np.array_equal(g@U,U)
      and np.array_equal(np.linalg.matrix_power(g,6),E))
lookup={tuple(a.flat):i for i,a in enumerate(B)}
def normalize_mod4(a):
    a=a.copy()%4;rank=0
    for col in range(6):
        idx=next((j for j in range(rank,3)if a[j,col]%2),None)
        if idx is None:continue
        a[[rank,idx]]=a[[idx,rank]];a[rank]=a[rank]*int(a[rank,col])%4
        for j in range(3):
            if j!=rank:a[j]=(a[j]-a[j,col]*a[rank])%4
        rank+=1
        if rank==3:break
    return a
perm={int(j):lookup[tuple(normalize_mod4(B[j]@g.T).flat)]for j in packet}
check('local cusp action preserves packet',set(perm.values())==set(map(int,packet)))
rem=set(perm);cycles=[]
while rem:
    start=min(rem);o=[start];p=perm[start]
    while p!=start:o.append(p);p=perm[p]
    rem-=set(o);cycles.append(len(o))
check('local packet action has 96 three-cycles and 48 six-cycles',
      cycles.count(3)==96 and cycles.count(6)==48 and len(cycles)==144)

out={'assertion_groups':len(checks),'checks':checks,'binary_kernels':135,
     'free_level_four_kernels':8640,'tail_planes':256,
     'inherited_split_blind_kernels':648,'blind_kernels_with_principal_CM_factor':36,
     'cusp_indecomposable_packet':576,
     'first_step_kernels':36,'good_free_lifts_per_first_step':16,
     'explicit_kernel_basis':Kstar.tolist(),'U_basis':U.tolist(),'W_basis':W.tolist(),
     'source_quotient_j':[int(j1),int(j2)],'cm_lines':list(cm_lines.values()),
     'packet_indices':packet.tolist(),
     'local_order_six_cycles':{'3':96,'6':48},
     'scope':'Exact finite module and polynomial calculations; proper geometric families, polarization interpretation and Torelli reconstruction are separate written arguments. No stress score or field discriminant is computed.'}
(ROOT/'results.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items()if k not in ('checks','packet_indices','cm_lines')},indent=2))
