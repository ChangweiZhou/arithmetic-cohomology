#!/usr/bin/env python3
"""Exact checks for a cusp-supported global twist and orbifold base change.

These checks verify polynomial/rational identities, not stable-model geometry,
Arakelov metrics, a complete field discriminant, or a Lean theorem.
"""
from __future__ import annotations
import argparse
from fractions import Fraction as Q
from math import gcd, isqrt, lcm
from pathlib import Path
import json
import sympy as sp


def valuation(n: int, p: int) -> int:
    if n == 0:
        raise ValueError('valuation of zero is not used')
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def qval(x: Q, p: int) -> int:
    return valuation(x.numerator, p) - valuation(x.denominator, p)


def rational_sqrt(x: Q) -> Q:
    if x < 0:
        raise ValueError('negative square')
    a, b = isqrt(x.numerator), isqrt(x.denominator)
    if a*a != x.numerator or b*b != x.denominator:
        raise ValueError('not a rational square')
    return Q(a, b)


def elliptic_model(c: int, a0: Q):
    # Shift the quartic y^2=c(432 a^4-1) to a rational point.
    aa, bb = Q(432*c), 4*432*c*a0
    cc, dd, ee = 6*432*c*a0*a0, 4*432*c*a0**3, 432*c*a0**4-c
    s = rational_sqrt(ee)
    a1 = dd/s
    a2 = cc-dd*dd/(4*s*s)
    a3, a4 = 2*s*bb, -4*s*s*aa
    a6 = a2*a4
    coeffs = (a1, a2, a3, a4, a6)
    x, y = -2*a0, s
    point = ((2*s*(y+s)+dd*x)/x**2,
             (4*s*s*(y+s)+2*s*(dd*x+cc*x*x)-dd*dd*x*x/(2*s))/x**3)
    def inverse(X: Q, Y: Q):
        if Y == 0:
            raise ValueError('inverse chart pole')
        x = (2*s*(X+cc)-dd*dd/(2*s))/Y
        return x+a0, -s+x*(X*x-dd)/(2*s)
    return coeffs, point, inverse


def on_curve(P, a) -> bool:
    if P is None:
        return True
    x, y = P
    a1, a2, a3, a4, a6 = a
    return y*y+a1*x*y+a3*y == x**3+a2*x*x+a4*x+a6


def add(P, R, a):
    if P is None:
        return R
    if R is None:
        return P
    x, y = P
    X, Y = R
    a1, a2, a3, a4, a6 = a
    if x == X and y+Y+a1*x+a3 == 0:
        return None
    slope = ((3*x*x+2*a2*x+a4-a1*y)/(2*y+a1*x+a3)
             if P == R else (Y-y)/(X-x))
    intercept = y-slope*x
    xx = slope*slope+a1*slope-a2-x-X
    yy = -(slope+a1)*xx-intercept-a3
    out = (xx, yy)
    assert on_curve(out, a)
    return out


def discriminant(a):
    a1, a2, a3, a4, a6 = a
    b2, b4, b6 = a1*a1+4*a2, a1*a3+2*a4, a3*a3+4*a6
    b8 = a1*a1*a6+4*a2*a6-a1*a3*a4+a2*a3*a3-a4*a4
    return -b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6


def main(output: Path):
    checks = []
    def check(name: str, result: bool):
        if not result:
            raise AssertionError(name)
        checks.append(name)

    X,Y,Z,a,b,xi,z = sp.symbols('X Y Z a b xi z')
    f = (X**2+2*Z**2)*(X**2-8*X*Z-2*Z**2)
    ft = (X*Z-(a-xi)*Y**2)**2-a**2*f
    finf = (b*X*Z-(1-xi*b)*Y**2)**2-f
    check('global infinity chart identity', sp.cancel(b*b*ft.subs(a,1/b)-finf)==0)
    check('smooth cyclic-four infinity equation', sp.expand(finf.subs(b,0)-(Y**4-f))==0)
    check('binary quartic discriminant', sp.discriminant(f.subs({X:z,Z:1}),z)==-2**14*3**6)
    check('binary quartic avoids zero and infinity', f.subs(X,0)==-4*Z**4 and f.subs(Z,0)==X**4)
    cp = 432*a**4-1
    div = 432*(a**3+xi*a*a+xi**2*a+xi**3)
    check('cusp factor exactly divided', sp.expand(cp-(a-xi)*div)==432*xi**4-1)
    check('cusp derivative', sp.diff(cp,a).subs(a,xi)==1728*xi**3)
    r=sp.symbols('r')
    check('fixed cusp field xi=r/6', sp.rem(432*(r/6)**4-1,r**4-3,r)==0)
    # Concrete rational positive control; test every projective chart.
    control = 4*(X*Z-Y**2)**2-f
    for v,others in [(X,(Y,Z)),(Y,(X,Z)),(Z,(X,Y))]:
        p=sp.expand(control.subs(v,1))
        G=sp.groebner([p,sp.diff(p,others[0]),sp.diff(p,others[1])],*others)
        check('control smooth on '+str(v)+'=1', list(G)==[1])

    table=[]
    for k in range(6):
        eps=k%2
        original=6//gcd(6,k)
        tail=6//gcd(6,k+3*eps)
        main_order=2 if eps else 1
        new=lcm(main_order,tail)
        check('cusp inertia unchanged k='+str(k),new==original)
        table.append(dict(k_mod_6=k,twist_ramified=bool(eps),old=original,new=new))
    for k in range(1,301):
        eps=k%2
        check('integer cusp depth '+str(k),lcm(2 if eps else 1,6//gcd(6,k+3*eps))==6//gcd(6,k))

    # Orbifold RH correction: a check of the local identity, not a cover census.
    n_local=0
    for e in range(1,13):
        for m in range(1,121):
            g=gcd(e,m);ep=e//g
            lhs=Q(m-1)+1-Q(1,ep)-m*(1-Q(1,e))
            rhs=Q(m-g,e)
            assert lhs==rhs and rhs>=0
            n_local+=1
    check('1440 local orbifold identities',n_local==1440)
    k_old=-2+4*Q(5,6)+Q(1,2)
    k_new=-2+4*Q(5,6)
    k_ell=4*Q(2,3)
    check('untwisted orbifold degree',k_old==Q(11,6))
    check('coherent twist orbifold degree',k_new==Q(4,3))
    check('cusp-double-cover orbifold degree',k_ell==2*k_new)
    check('geometric ratios, not arithmetic admissions',Q(9,4)*k_old==Q(33,8) and Q(9,4)*k_new==3 and Q(9,4)*k_ell/2==3)

    # Explicit cyclic stable base cover: z^6=(a^2-xi^2)(a^2+xi^2)^5.
    cover_rhs=(a*a-xi*xi)*(a*a+xi*xi)**5
    check('stable cover polynomial degree', sp.degree(cover_rhs,a)==12)
    exponents=[1,1,5,5]
    check('stable cover kills all four inertias', all(gcd(6,k)==1 for k in exponents))
    check('no extra infinity ramification on stable cover',sum(exponents)%6==0)
    genus=1+(-12+sum(6-gcd(6,k) for k in exponents))//2
    check('explicit stable base genus five',genus==5)
    check('stable pullback signature and Noether arithmetic',6*Q(1,3)==2 and 6*Q(2,3)==4 and 9*2==6+3*4)
    check('stable cover preserves geometric ratio three',Q(9,4)*(2*genus-2)/6==3)

    # Independently regenerate all 34 rational rows; no rank oracle needed.
    streams=[]
    for c,a0,N in [(26,Q(1,2),16),(11,Q(1,4),12),(23,Q(131,275),9)]:
        coeffs,gen,inverse=elliptic_model(c,a0)
        check('initial point on model c='+str(c),on_curve(gen,coeffs))
        disc=discriminant(coeffs)
        point=None;rows=[];cert=None
        for n in range(1,N+1):
            point=add(point,gen,coeffs)
            assert point is not None
            if cert is None:
                for p in [5,7,11,13,17,19,23,29,31,37,41,43,47,53]:
                    if (all(v==0 or qval(v,p)>=0 for v in coeffs)
                        and qval(disc,p)==0 and point[0]!=0 and point[1]!=0
                        and qval(point[0],p)==-2 and qval(point[1],p)==-3):
                        cert=dict(n=n,p=p,x=str(point[0]),y=str(point[1]),parameter_valuation=1)
                        break
            if n<2:
                continue
            aa,yy=inverse(*point)
            check(f'quartic inverse c={c} n={n}', yy*yy==c*(432*aa**4-1))
            u,v=aa.numerator,aa.denominator
            P=432*u**4-v**4
            check(f'positive smooth parameter c={c} n={n}',u!=0 and P>0 and P%c==0)
            w=isqrt(P//c)
            check(f'whole integer square identity c={c} n={n}',P==c*w*w)
            rows.append(dict(n=n,a=str(aa),u_digits=len(str(abs(u))),v_digits=len(str(v)),P_equals_c_w_squared=True))
        check('nonzero formal-group certificate c='+str(c),cert is not None)
        streams.append(dict(c=c,rows=rows,formal_group_certificate=cert))
    check('34 regenerated rows',sum(len(s['rows']) for s in streams)==34)
    out=dict(status='PASS',scope='Exact algebra and rational points; not stable/metric or Lean certification',
             named_checks=len(checks),checks=checks,cusp_table=table,orbifold_local_cases=n_local,
             geometric_degree_ratios=dict(untwisted=str(Q(33,8)),coherent_twist='3',elliptic_base_cover='3'),
             arithmetic_stream_rows=34,streams=streams)
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:out[k] for k in ['status','named_checks','orbifold_local_cases','arithmetic_stream_rows']},indent=2))
    print('Formal-group witnesses:',[(s['c'],s['formal_group_certificate']['n'],s['formal_group_certificate']['p']) for s in streams])

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=Path(__file__).with_name('results.json'))
    main(parser.parse_args().output)
