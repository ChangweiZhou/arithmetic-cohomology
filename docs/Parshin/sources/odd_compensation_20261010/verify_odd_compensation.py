#!/usr/bin/env python3
"""Exact arithmetic regression tests for the odd-prime compensation note.

Mathematical claims are proved in the accompanying .md/.tex; finite tests and
symbolic identities are not offered as scheme-theoretic verification.
"""
import argparse
import json
from math import gcd
import sympy as sp


def v2(n):
    n = abs(int(n))
    assert n
    return (n & -n).bit_length() - 1


def oddpart(n):
    return abs(int(n)) >> v2(n)


def audit_pair(u, v):
    assert u > 0 and v > 0 and gcd(u, v) == 1
    q = 4*u**4 - v**4
    assert q != 0
    q_odd = oddpart(q)
    u_odd = oddpart(u)
    m = max(2*u, v)
    assert v2(q) == (2 if v % 2 == 0 else 0)
    assert q_odd >= u*u
    assert q_odd >= u_odd*u_odd
    assert 4*q_odd >= m*m
    if v % 2 == 0:
        w = v//2
        assert u%2 == 1
        assert q_odd == abs(u*u-2*w*w)*(u*u+2*w*w)
    else:
        assert q_odd == abs(2*u*u-v*v)*(2*u*u+v*v)
    return q_odd, m


def symbolic_node_test():
    y,z,a=sp.symbols('y z a', nonzero=True)
    F=(z-y*y)**2-a*a*(1+z**4)
    Fy=sp.diff(F,y)
    Fz=sp.diff(F,z)
    Fyy=sp.diff(Fy,y)
    Fzz=sp.diff(Fz,z)
    Fyz=sp.diff(Fy,z)
    z0=sp.symbols('z0', nonzero=True)
    # Formal reduction z0^2=1/(2a^2), a unit; use powers without roots.
    def reduce_z(expr):
        num=sp.cancel(expr).as_numer_denom()[0]
        den=sp.cancel(expr).as_numer_denom()[1]
        return sp.factor(sp.rem(num,2*a*a*z0*z0-1,z0) /
                         sp.rem(den,2*a*a*z0*z0-1,z0))
    subs={y:0,z:z0}
    F0=reduce_z(F.subs(subs))
    assert sp.simplify(F0- (1-4*a**4)/(4*a**2))==0
    assert sp.simplify(Fy.subs(subs))==0
    assert reduce_z(Fz.subs(subs))==0
    assert reduce_z(Fzz.subs(subs)) == -4
    assert sp.factor(Fyy.subs(subs)) == -4*z0
    assert sp.factor(Fyz.subs(subs)) == 0
    assert sp.factor((-4)*(-4*z0)) == 16*z0
    return {'critical_value':str(F0),'Hessian_yy':'-4*z0','Hessian_zz':'-4','Hessian_det':'16*z0'}


def pell_audit(n):
    u,v=1,2
    out=[]
    for k in range(n):
        assert v*v-2*u*u==2
        assert v%2==0 and u%2==1 and gcd(u,v)==1
        q=4*u**4-v**4
        assert q == -4*(2*u*u+1)
        assert oddpart(q)==2*u*u+1
        out.append({'k':k,'u':u,'v':v,'Q_odd':oddpart(q)})
        u,v=3*u+2*v,4*u+3*v
    return out


def run(bound,pell_terms):
    count=0
    worst=None
    for u in range(1,bound+1):
        for v in range(1,bound+1):
            if gcd(u,v)!=1:
                continue
            qo,m=audit_pair(u,v)
            count +=1
            if worst is None or qo*worst[2] < worst[0]*m*m:
                # compare qodd/M^2 by cross multiplication.
                worst=(qo,u,m*m,v)
    node=symbolic_node_test()
    pell=pell_audit(pell_terms)
    return {'arithmetic_pairs_checked':count,'max_u_v':bound,
            'minimum_checked_Qodd_over_M_squared':
               {'numerator':worst[0],'denominator':worst[2],
                'u':worst[1],'v':worst[3]},
            'symbolic_node':node,'pell':pell,
            'verified_assertions':['Qodd>=u^2','4 Qodd>=M^2','v2(Q)=0 or 2',
                'odd-part factorization','critical value and unit Hessian',
                'Pell sharpness identity']}

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--bound',type=int,default=250)
    ap.add_argument('--pell-terms',type=int,default=12)
    args=ap.parse_args()
    print(json.dumps(run(args.bound,args.pell_terms),indent=2))
