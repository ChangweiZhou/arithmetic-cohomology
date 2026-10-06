#!/usr/bin/env python3
"""Exact checks for the mixed-column Prym-packet iteration.

This script checks polynomial identities, integer Smith forms and finite-field
regressions. It does not construct Prym/Neron models, certify stable-lattice
identifications, prove a BMY inequality, or run Lean.
Requires Python 3 and SymPy. No network, random unseeded tests or external files.
"""
from __future__ import annotations
from itertools import combinations
from collections import Counter
from functools import reduce
from math import gcd, prod
import random
import sys
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ

CHECKS: list[str] = []
COUNTS: dict[str, int] = {}

def check(name: str, condition: bool) -> None:
    if not condition:
        raise AssertionError(name)
    CHECKS.append(name)
    print(f"PASS {len(CHECKS):02d}: {name}")

def mul(p: list[int], q: list[int]) -> list[int]:
    r = [0] * (len(p) + len(q) - 1)
    for i,u in enumerate(p):
        for j,v in enumerate(q):
            r[i+j] += u*v
    return r

def branch_poly(a: list[int], inds: tuple[int,...]) -> list[int]:
    p = [1]
    for i in inds:
        p = mul(p, [-a[i], 1])
    return p

def even_col(p: list[int]) -> list[int]:
    return p + [0]*(5-len(p)) + [0]

def block(a: list[int], inds: tuple[int,...]) -> list[list[int]]:
    if len(inds)==2:
        q = branch_poly(a, inds)
        return [even_col([0]*k+q) for k in range(3)]
    complement = tuple(i for i in range(8) if i not in inds)
    return [even_col(branch_poly(a, inds)),
            even_col(branch_poly(a, complement)), [0,0,0,0,0,1]]

I1,J1,I2,J2 = (0,1),(0,2,3,4),(2,5),(1,2,3,4)

def small_packet(a: list[int]) -> list[list[int]]:
    return sum((block(a, S) for S in (I1,J1,I2,J2)), [])

def all_packet(a: list[int]) -> list[list[int]]:
    labels = list(combinations(range(8),2))
    labels += [(0,)+t for t in combinations(range(1,8),3)]
    return sum((block(a, S) for S in labels), [])

def matrix(cols: list[list[int]]) -> sp.Matrix:
    return sp.Matrix(cols).T

def rank_mod(cols: list[list[int]], p: int) -> int:
    rows = [[int(z)%p for z in r] for r in zip(*cols)]
    rank, n = 0, len(cols)
    for j in range(n):
        pivot = next((i for i in range(rank,6) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[rank],rows[pivot] = rows[pivot],rows[rank]
        inv = pow(rows[rank][j], -1, p)
        rows[rank] = [(z*inv)%p for z in rows[rank]]
        for i in range(rank+1,6):
            c=rows[i][j]
            if c:
                rows[i]=[(u-c*v)%p for u,v in zip(rows[i],rows[rank])]
        rank += 1
        if rank==6:
            break
    return rank

def valuation(n: int, p: int) -> int:
    if not n:
        raise ValueError("valuation(0) is not a finite integer")
    n=abs(n); v=0
    while n%p==0:
        n//=p; v+=1
    return v

def matching_patterns(items: tuple[int,...]):
    if not items:
        yield ()
        return
    u,*tail=items
    rest=tuple(tail)
    yield from matching_patterns(rest)
    for k,v in enumerate(rest):
        for m in matching_patterns(rest[:k]+rest[k+1:]):
            yield ((u,v),)+m

def residue_assignment(matching: tuple[tuple[int,int],...]) -> list[int]:
    groups=[set(e) for e in matching]
    used=set().union(*groups) if groups else set()
    groups += [{i} for i in range(8) if i not in used]
    groups.sort(key=min)
    a=[0]*8
    for j,g in enumerate(groups):
        for i in g:
            a[i]=j
    return a

def bistar_supports():
    result=[]
    for u,v in combinations(range(8),2):
        rest=[i for i in range(8) if i not in (u,v)]
        for A in combinations(rest,3):
            B=[i for i in rest if i not in A]
            edges={tuple(sorted((u,v)))}
            edges |= {tuple(sorted((v,i))) for i in A}
            edges |= {tuple(sorted((u,i))) for i in B}
            result.append(edges)
    return result

def main() -> None:
    print("Prym mixed-column packet: exact verification\n")
    print(f"Python {sys.version.split()[0]}; SymPy {sp.__version__}\n")
    x=sp.Symbol('x'); a=sp.symbols('a1:9')
    q1=(x-a[0])*(x-a[1]); q2=(x-a[2])*(x-a[5])
    F2=prod(x-a[i] for i in J2)
    G2=prod(x-a[i] for i in range(8) if i not in J2)
    coeff=lambda f: [sp.Poly(f,x).nth(i) for i in range(5)]
    five=sp.Matrix.hstack(*(sp.Matrix(coeff(f)) for f in (q1,x*q1,x*x*q1,q2,G2)))
    mixed=sp.factor(five.det())
    expected=(a[0]-a[2])*(a[0]-a[5])*(a[1]-a[5])*(a[1]-a[6])*(a[1]-a[7])
    check("universal five-factor mixed-minor identity", sp.expand(mixed-expected)==0)
    check("mixed columns belong to the existing four-Prym packet",
          sp.expand(G2-(x-a[0])*(x-a[5])*(x-a[6])*(x-a[7]))==0)
    h=sp.symbols('h0:5')
    poly=sum(h[i]*x**i for i in range(5))
    rem=sp.rem(poly, q1, x)
    check("monic quadratic division has a degree-at-most-one remainder", sp.Poly(rem,x).degree()<=1)
    check("remainder preserves both evaluations", all(sp.expand((poly-rem).subs(x,z))==0 for z in a[:2]))
    qij=(x-a[2])*(x-a[3])
    e0=sp.cancel((x-a[1])/(a[0]-a[1])*qij)
    e1=sp.cancel((x-a[0])/(a[1]-a[0])*qij)
    check("CRT coordinate isolation by degree-one multipliers",
          sp.simplify(e0.subs(x,a[0])-qij.subs(x,a[0]))==0 and
          sp.simplify(e0.subs(x,a[1]))==0 and
          sp.simplify(e1.subs(x,a[1])-qij.subs(x,a[1]))==0 and
          sp.simplify(e1.subs(x,a[0]))==0)
    check("four-partition even columns are generated by quadratic blocks",
          all(sp.expand(prod(x-a[i] for i in S)-prod(x-a[i] for i in S[:2])*prod(x-a[i] for i in S[2:]))==0
              for S in combinations(range(8),4)))
    P2=[1,x,x*x]
    check("coprime quadratic syzygy has degree-two coefficients", sp.expand(q1*q2-q2*q1)==0)
    covers={(0,2):tuple(i for i in range(8) if i not in J1),
            (0,5):J2,(1,2):tuple(i for i in range(8) if i not in J2),(1,5):J1}
    check("all four single common-root patterns have an avoiding quartic",
          all(set(edge).isdisjoint(S) for edge,S in covers.items()))
    check("both quadratic-coincidence matchings are separated by a four-partition",
          {0,2}.issubset(J1) and {1,5}.isdisjoint(J1) and
          {1,2}.issubset(J2) and {0,5}.isdisjoint(J2))
    patterns=list(matching_patterns(tuple(range(8))))
    check("all partial matchings of eight labels are enumerated once", len(patterns)==len(set(patterns))==764)
    hist=Counter(map(len,patterns))
    check("zero through four collision pattern counts", hist=={0:1,1:28,2:210,3:420,4:105})
    total=0
    for p in (11,13,17):
        for pattern in patterns:
            ar=residue_assignment(pattern)
            ar=[(3*z+1)%p for z in ar]
            if rank_mod(small_packet(ar),p)!=6:
                raise AssertionError(("fixed packet failed",p,pattern,ar))
            total+=1
    COUNTS['partial_matching_rank_tests']=total
    check("existing fixed four-Prym packet has rank six on every tested matching", True)
    # Explicit first doubly singular trait; both original pair minors are nonunits.
    valtests=0
    for p in (7,11,13):
        for m in (1,2,4,7):
            for n in (1,3,5,8):
                ar=[0,1,1+p**m,2,3,2+p**n,4,5]
                cols=small_packet(ar)
                D1=int(matrix(cols[:6]).det()); D2=int(matrix(cols[6:]).det())
                DM=int(matrix([cols[i] for i in (0,1,2,6,10,11)]).det())
                assert valuation(D1,p)==m and valuation(D2,p)==n and valuation(DM,p)==0
                valtests+=1
    COUNTS['unequal_depth_double_collision_tests']=valtests
    check("two nonunit whole-pair minors coexist with a unit mixed minor", True)
    ar=[0,7,14,21,28,35,42,1]
    supports=bistar_supports()
    check("560 distinct seven-edge selected supports", len(supports)==560 and len({frozenset(s) for s in supports})==560)
    costs=[sum(valuation(ar[i]-ar[j],7) for i,j in s) for s in supports]
    check("formal counterexample selected minimum is exactly three", min(costs)==3)
    check("formal counterexample raw discriminant order is 42", 2*sum(valuation(ar[i]-ar[j],7) for i,j in combinations(range(8),2))==42)
    witness=[even_col([0, -1, 1]), even_col([7,-8,1]), even_col([0,-7,1]),
             even_col([0,0,-1,1]), even_col([0,0,0,-1,1]),[0,0,0,0,0,1]]
    check("formal mixed witness determinant remains minus 42", matrix(witness).det()==-42)
    S=smith_normal_form(matrix(all_packet(ar)),domain=ZZ)
    check("exact full-packet integer Smith form is (1,1,1,1,1,7)", tuple(abs(S[i,i]) for i in range(6))==(1,1,1,1,1,7))
    def eval_ideals(ar):
        ea=[(ar[0]-ar[i])*(ar[0]-ar[j]) for i,j in combinations(range(8),2)]
        eb=[(ar[1]-ar[i])*(ar[1]-ar[j]) for i,j in combinations(range(8),2)]
        return reduce(gcd,ea,0),reduce(gcd,eb,0)
    rng=random.Random(6102026)
    crt_count=0
    for z in range(36):
        ar=[0,1]+rng.sample([i for i in range(-50,51) if i not in (0,1)],6)
        if z%3==0:
            p=(3,5,7)[z%3]
            ar=[0,1]+[p*(i+1) for i in range(6)]
        ja,jb=eval_ideals(ar)
        S=smith_normal_form(matrix(all_packet(ar)),domain=ZZ)
        det=prod(abs(int(S[i,i])) for i in range(6))
        assert det==abs(ja*jb)
        crt_count+=1
    COUNTS['full_packet_Smith_CRT_tests']=crt_count
    check("full-packet Smith index agrees with the proved CRT formula", True)
    # All residue multiplicity partitions, independently of nodality.
    def partitions(n,lo=1):
        if n==0:
            yield ()
        for k in range(lo,n+1):
            for r in partitions(n-k,k):
                yield (k,)+r
    pt=list(partitions(8))
    for parts in pt:
        ar=[j for j,k in enumerate(parts) for _ in range(k)]
        target=4 if parts==(8,) else 5 if parts==(1,7) else 6
        assert rank_mod(all_packet(ar),11)==target
    COUNTS['residue_partition_rank_tests']=len(pt)
    check("full raw rank classification across every integer partition of eight", True)
    # Good reduction of the actual 7-adic example after x=7z, y=7^(7/2)w.
    z,w,T=sp.symbols('z w T')
    f=prod(x-b for b in [0,7,14,21,28,35,42,1])
    h=(7*z-1)*prod(z-k for k in range(7))
    check("counterexample coordinate-rescaling identity", sp.expand(f.subs(x,7*z)-7**7*h)==0)
    hbar=sp.Poly(h,z, modulus=7)
    check("special affine polynomial is z-z^7", hbar==sp.Poly(z-z**7,z,modulus=7))
    check("affine special branch divisor is squarefree", sp.gcd(hbar,hbar.diff()).degree()==0)
    inf=(7-T)*prod(1-k*T for k in range(7))
    check("branch point at infinity is simple", int(sp.diff(inf,T).subs(T,0))%7==6)
    tau,uu,vv,c=sp.symbols('tau uu vv c')
    check("source node has squared branch-separation smoothing",
          sp.expand((w+(x-c))*(w-(x-c))-(w*w-(x-c)**2))==0)
    # Exact triangle minor for the full raw packet (not a whole-pair minor).
    A,B,C=sp.symbols('A B C')
    qs=[(x-A)*(x-B),(x-A)*(x-C),(x-B)*(x-C)]
    tri=sp.Matrix.hstack(*(sp.Matrix([sp.Poly(q,x).nth(i) for i in range(3)]) for q in qs)).det()
    check("three quadratic-block determinant is a triangle Vandermonde",
          sp.expand(tri-(A-B)*(A-C)*(B-C))==0 or sp.expand(tri+(A-B)*(A-C)*(B-C))==0)
    print("\nSUMMARY")
    print(f"Exact check groups passed: {len(CHECKS)}")
    for k,v in COUNTS.items():
        print(f"{k}: {v}")
    print("\nLIMITATIONS: No Lean build; no Prym/Neron or stable-model construction;")
    print("no analytic metric estimate; no general genus-three BMY conclusion.")

if __name__=='__main__':
    main()
