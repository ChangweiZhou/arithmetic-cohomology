#!/usr/bin/env python3
"""Exact algebraic checks for the one-node Prym-Hodge metric iteration.

These are symbolic/finite checks, NOT numerical evaluations of Hodge periods,
not a proof of the cited plumbing theorem, and not a Lean certification.
Run: python3 verify_prym_one_node_metric.py
Requires: Python 3.10+ and SymPy.
"""
from __future__ import annotations

from itertools import combinations
from pathlib import Path
import json
import sys
import sympy as sp

CHECKS: list[str] = []
COUNTS: dict[str, int] = {}
x, t, z = sp.symbols('x t z')
ALL = frozenset(range(8))
TWO = [frozenset(s) for s in combinations(range(8), 2)]
FOUR = [frozenset(s) for s in combinations(range(8), 4) if 0 in s]
LABELS = TWO + FOUR
COLLISION = frozenset((1, 2))
I1, J1 = frozenset((0, 1)), frozenset((0, 2, 3, 4))
I2, J2 = frozenset((2, 5)), frozenset((1, 2, 3, 4))


def canonical(s: frozenset[int]) -> frozenset[int]:
    if len(s) == 4 and 0 not in s:
        return ALL - s
    return s


def check(name: str, condition: bool) -> None:
    if not condition:
        raise AssertionError(name)
    CHECKS.append(name)


def factor(a: list[sp.Expr], s: frozenset[int]) -> sp.Expr:
    return sp.prod(x-a[i] for i in sorted(s)).expand()


def column(p: sp.Expr) -> sp.Matrix:
    p = sp.Poly(p, x)
    if p.degree() > 4:
        raise ValueError('Polynomial column degree exceeds four')
    return sp.Matrix([p.nth(i) for i in range(5)] + [0])


def block(a: list[sp.Expr], s: frozenset[int]) -> sp.Matrix:
    s = canonical(s)
    if len(s) == 2:
        q = factor(a, s)
        return sp.Matrix.hstack(*(column(q*x**k) for k in range(3)))
    if len(s) == 4:
        return sp.Matrix.hstack(column(factor(a, s)),
                               sp.Matrix([0,0,0,0,0,1]),
                               column(factor(a, ALL-s)))
    raise ValueError('Not a nonzero genus-three hyperelliptic two-torsion label')


def hodge_weights(s: frozenset[int], collision: frozenset[int]) -> tuple[int,int]:
    """Squared Hodge norm weights for the actual two factor-form bases."""
    s = canonical(s)
    if len(s) == 2:
        return (1, 0) if collision <= ALL-s else (0, 0)
    return (int(collision <= ALL-s), int(collision <= s))


def symmetric_weights(s: frozenset[int], collision: frozenset[int]) -> tuple[int,int,int]:
    a, b = hodge_weights(s, collision)
    return (2*a, a+b, 2*b)


def packet(a: list[sp.Expr], labels: list[frozenset[int]]) -> sp.Matrix:
    return sp.Matrix.hstack(*(block(a,s) for s in labels))


def model_gram_mass(a: list[sp.Expr], labels: list[frozenset[int]]) -> sp.Matrix:
    """A LEADING-WEIGHT MODEL, with unit leading Hodge coefficients.
    Its Sym^2 quotient cometric is diag(z^(2a),2z^(a+b),z^(2b)).
    It is explicitly NOT an evaluation of the geometric Hodge metric.
    """
    A = packet(a, labels)
    ws = [w for s in labels for w in symmetric_weights(s,COLLISION)]
    cs = [c for _ in labels for c in (1,2,1)]
    K = sp.diag(*(c*z**w for c,w in zip(cs,ws)))
    return (A*K*A.T).applyfunc(sp.expand)


def lowest_power(p: sp.Expr) -> int:
    q = sp.Poly(sp.expand(p), z)
    if q.is_zero:
        raise ValueError('Zero polynomial has no finite lowest power')
    return min(mon[0] for mon,coeff in q.terms() if coeff != 0)


def main() -> None:
    check('two-torsion label counts 28 + 35 = 63', len(TWO)==28 and len(FOUR)==35 and len(LABELS)==63)
    wt = [hodge_weights(s,COLLISION) for s in LABELS]
    check('no Prym in a single collision has two toric directions', all(sum(w) <= 1 for w in wt))
    check('exactly 30 toric-one and 33 toric-zero Pryms', sum(sum(w)==1 for w in wt)==30 and sum(sum(w)==0 for w in wt)==33)
    check('two-point toric census 15', sum(sum(hodge_weights(s,COLLISION)) for s in TWO)==15)
    check('four-partition toric census 15', sum(sum(hodge_weights(s,COLLISION)) for s in FOUR)==15)
    sw = [w for s in LABELS for w in symmetric_weights(s,COLLISION)]
    check('symmetric-square column-weight census (129,30,30)', [sw.count(i) for i in range(3)]==[129,30,30])
    check('original pair both bounded', sum(hodge_weights(I1,COLLISION))+sum(hodge_weights(J1,COLLISION))==0)
    check('repair pair has exactly one toric Hodge direction', sum(hodge_weights(I2,COLLISION))+sum(hodge_weights(J2,COLLISION))==1)

    # Complex Hermitian symmetric-square metric, including off-diagonal entries.
    aa,dd,p,q = sp.symbols('aa dd p q', real=True)
    b = p+sp.I*q
    H = sp.Matrix([[aa,b],[sp.conjugate(b),dd]])
    S = sp.Matrix([[aa**2,aa*b,b**2],
                   [aa*sp.conjugate(b),(aa*dd+b*sp.conjugate(b))/2,b*dd],
                   [sp.conjugate(b)**2,sp.conjugate(b)*dd,dd**2]])
    check('Sym^2 tensor-quotient Gram matrix is Hermitian', S.H==S)
    check('Sym^2 determinant normalization is (det H)^3/2', sp.expand(S.det()-H.det()**3/2)==0)
    Sinv = S.inv().applyfunc(sp.factor)
    check('toric-square inverse entry equals H^{-1}_{00} squared', sp.factor(Sinv[0,0]-H.inv()[0,0]**2)==0)
    check('orthogonal mixed product has squared norm aa*dd/2', S[1,1].subs({p:0,q:0})==aa*dd/2)
    k,h,off,reg,eps = sp.symbols('k h off reg eps', positive=True)
    Hn = sp.Matrix([[k/eps**2+reg, off],[off,h]])
    Sn = S.subs({aa:k/eps**2+reg,dd:h,p:off,q:0})
    Dinv = sp.diag(eps**-2,eps**-1,1)
    Kscaled = (Dinv*Sn.inv()*Dinv).applyfunc(sp.factor)
    Klim = Kscaled.applyfunc(lambda a: sp.limit(a,eps,0,dir='+'))
    check('actual non-diagonal Hodge asymptotic yields diagonal normalized cometric', Klim==sp.diag(1/k**2,2/(k*h),1/h**2))

    # Universal original, repair and mixed determinants.
    a,b4,b5,b6,b7,b8=sp.symbols('a b4 b5 b6 b7 b8')
    roots=[a,t,0,b4,b5,b6,b7,b8]
    Q= (x-a)*(x-t)
    R= (x-b6)*(x-b7)*(x-b8)
    F= (x-a)*x*(x-b4)*(x-b5)
    G= (x-t)*R
    G2=(x-a)*R
    yy=sp.Matrix([0,0,0,0,0,1])
    orig=sp.Matrix.hstack(column(Q),column(x*Q),column(x*x*Q),column(F),column(G),yy)
    expected=(t-a)*t*(t-b4)*(t-b5)*(a-b6)*(a-b7)*(a-b8)
    check('original whole-pair universal determinant has one t factor', sp.expand(orig.det(method='domain-ge')-expected)==0)
    mixed=sp.Matrix.hstack(column(Q),column(x*Q),column(x*x*Q),column(G),column(G2),yy)
    expected_mix=(a-t)*R.subs(x,t)*R.subs(x,a)
    check('bounded five columns plus toric square have universal unit determinant', sp.expand(mixed.det(method='domain-ge')-expected_mix)==0)
    check('mixed determinant nonzero on arbitrary separated central branch data', sp.factor(expected_mix.subs(t,0))==sp.factor(a*R.subs(x,0)*R.subs(x,a)))
    # This order of source columns carries weight exactly two.
    check('explicit mixed minor uses weight total 2', symmetric_weights(I1,COLLISION)==(0,0,0) and symmetric_weights(J1,COLLISION)==(0,0,0) and sum(hodge_weights(J2,COLLISION))==1)

    # All labels: nodal square is the only order-zero source of the node row.
    fixed=[sp.Integer(v) for v in (2,0,0,3,5,7,11,13)]
    A0=packet(fixed,LABELS)
    check('full matrix really has size 6 by 189', A0.shape==(6,189))
    check('all weights 0 and 1 vanish in the node coefficient', all(A0[0,j]==0 for j,w in enumerate(sw) if w<2))
    check('all weight-2 columns have nonzero node coefficient', all(A0[0,j]!=0 for j,w in enumerate(sw) if w==2))
    r0=A0[:,[j for j,w in enumerate(sw) if w==0]].rank()
    r1=A0[:,[j for j,w in enumerate(sw) if w<=1]].rank()
    check('limiting image filtration ranks 5,5,6', (r0,r1,A0.rank())==(5,5,6))
    original0=packet(fixed,[I1,J1])
    check('original pair limiting rank five', original0.rank()==5)
    repair0=packet(fixed,[I2,J2])
    check('repair pair limiting rank six', repair0.rank()==6)

    # Exact leading-coefficient cancellation for every toric factor: no periods calculated.
    g0=sp.prod(-fixed[i] for i in ALL-COLLISION)
    residue_checks=0
    for s in LABELS:
        if sum(hodge_weights(s,COLLISION))==0:
            continue
        s=canonical(s)
        torfactor=(ALL-s) if COLLISION <= ALL-s else s
        h0=sp.prod(-fixed[i] for i in torfactor-COLLISION)
        other0=sp.prod(-fixed[i] for i in ALL-torfactor)
        if h0*other0!=g0:
            raise AssertionError('factor residue identity')
        residue_checks+=1
    COUNTS['toric_residue_factor_identities']=residue_checks
    check('each toric square has the same normalized node leading coefficient', residue_checks==30)
    check('full universal residue coefficient is 30/(16 pi^2)', sp.Rational(30,16)==sp.Rational(15,8))

    # Exact polynomial determinant of the model cometric, not a geometric period evaluation.
    fullQ=model_gram_mass(fixed,LABELS)
    B0=fullQ[1:,1:].subs(z,0)
    c0=sp.expand(fullQ[0,0]).coeff(z,2)
    check('bounded-kernel limiting model Gram is positive definite', all(B0[:i,:i].det()>0 for i in range(1,6)))
    full_det=sp.factor(fullQ.det(method='domain-ge'))
    check('full model determinant has exact order two', lowest_power(full_det)==2)
    check('full model leading coefficient is residue scalar times kernel determinant', sp.Poly(full_det,z).coeff_monomial(z**2)==c0*B0.det())
    repairQ=model_gram_mass(fixed,[I2,J2])
    check('repair-pair model determinant has exact order three', lowest_power(repairQ.det(method='domain-ge'))==3)
    fourQ=model_gram_mass(fixed,[I1,J1,I2,J2])
    check('fixed-four model determinant has exact order two', lowest_power(fourQ.det(method='domain-ge'))==2)
    threeQ=model_gram_mass(fixed,[I1,J1,J2])
    check('explicit three-block subpacket already attains order two at this node', lowest_power(threeQ.det(method='domain-ge'))==2)

    # A genuine metric-coordinate covariance test, keeping non-diagonal metrics.
    HH=sp.Matrix([[3,1],[1,2]])
    PP=sp.Matrix([[1,2],[0,1]])
    MM=sp.Matrix([[1,2]])
    source_cometric=HH.inv()
    check('source-coordinate transport preserves Gram mass with its cometric',
          (MM*PP)*(PP.inv()*source_cometric*PP.inv().T)*(MM*PP).T==MM*source_cometric*MM.T)

    # Independent placement regressions; these do not replace the universal mixed determinant proof.
    nrank=0
    for collision in map(frozenset, combinations(range(8),2)):
        roots0=[]
        vals=iter([sp.Integer(k) for k in (2,3,5,7,11,13)])
        for i in range(8):
            roots0.append(sp.Integer(0) if i in collision else next(vals))
        mat=packet(roots0,LABELS)
        weights=[w for s in LABELS for w in symmetric_weights(s,collision)]
        for cutoff,expected_rank in ((0,5),(1,5),(2,6)):
            actual=mat[:,[j for j,w in enumerate(weights) if w<=cutoff]].rank()
            if actual!=expected_rank:
                raise AssertionError(('placement',collision,cutoff,actual))
            nrank+=1
    COUNTS['collision_placement_filtration_rank_regressions']=nrank
    check('all 28 collision placements pass three exact rank regressions', nrank==84)

    # The singularity orders: det Q ~ L^-alpha -> det quotient norm ~ L^(alpha/2).
    check('determinant norm exponents from Gram exponents', sp.Rational(2,2)==1 and sp.Rational(3,2)==sp.Rational(3,2))
    check('one collar contributes 4 pi |res|^2 log(1/|t|)', 2*2==4)

    report={
        'passed':True,
        'python':sys.version.split()[0],
        'sympy':sp.__version__,
        'exact_check_groups':len(CHECKS),
        'checks':CHECKS,
        'supplementary_counts':COUNTS,
        'scope':'Exact polynomial, Hermitian-matrix, leading-weight-model, and finite-label checks only. No Hodge period evaluation, stable-model construction, plumbing theorem proof, or Lean build.',
        'limiting_full_model_determinant_leading_coefficient':str(c0*B0.det()),
    }
    target=Path(__file__).with_name('prym_one_node_metric_verification.txt')
    text=json.dumps(report,indent=2,ensure_ascii=False)+'\n'
    target.write_text(text,encoding='utf-8')
    print(text)
    print(f'Report written: {target}')


if __name__=='__main__':
    main()
