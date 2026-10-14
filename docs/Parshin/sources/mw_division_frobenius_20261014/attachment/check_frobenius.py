#!/usr/bin/env python3
"""Exact finite specialization controls for the possible Ceresa coefficient.

This program does NOT prove an identity involving a Ceresa/Poincare cycle.
It verifies the explicitly computed Frobenius shadow after retaining the
ordered-Prym quadratic character. No floating-point arithmetic is used.
Requires Python 3.10+ and SymPy. Run in this directory.
"""
from __future__ import annotations
import json
from math import gcd, lcm
from pathlib import Path
from typing import Optional
import sympy as s
import finite_arithmetic as f

Point = Optional[tuple[int, int]]
ROOT = Path(__file__).resolve().parent
checks: list[str] = []

def check(label: str, value: bool) -> None:
    if not value:
        raise AssertionError(label)
    checks.append(label)

def on_curve(P: Point, p: int) -> bool:
    return P is None or (P[1]**2-P[0]**3-9*P[0]) % p == 0

def direct_source_census(k: int, p: int) -> tuple[int, Point]:
    """Independent enumeration of source points, not quotient-fibre counts."""
    count, total = 0, None
    inv2 = pow(2, -1, p)
    for x in range(p):
        ff = (x*x+2)*(x*x-8*x-2) % p
        for y in range(p):
            e = (k*x-y*y) % p
            if e*e % p != ff:
                continue
            count += 1
            P = ((e+x*x-4*x)*inv2 % p,
                 ((e+x*x-4*x-8)*(1-x*inv2)+10) % p)
            check(f'quotient point on E p{p} x{x} y{y}', on_curve(P,p))
            total = f.add(total, P, p)
    # In X=1,Z=0 the source has Y^4=1. Y^2=1 maps to T;
    # Y^2=-1 maps to O. Here p=3 mod4, so precisely two T images.
    for y in range(p):
        if pow(y,4,p) == 1:
            count += 1
            total = f.add(total, (4, -10 % p) if y*y % p == 1 else None,p)
    return count,total

def main() -> None:
    rows = []
    for p in s.primerange(11,110):
        accepted = 0
        for z in range(1,p):
            row = f.run(int(p),z)
            if row is None:
                continue
            if row.get('bad_sign'):
                raise AssertionError(f'Unresolved sign: {row}')
            check(f'zero Frobenius traces p{p} z{z}', row['a_B']==0 and row['N_E']==p+1)
            check(f'source count p{p} z{z}', row['N_C']==p+1)
            k,kap = row['k'],row['kappa']
            t2 = 16*(z-4)**2*pow(z*z+16,-1,p) % p
            character = f.leg(t2,p)
            check(f'ordered Prym character nonzero p{p} z{z}', character in (-1,1))
            # The displayed B_z differs by this quadratic character from the
            # source Prym. This factor was immaterial for nonvanishing, but
            # it must be included before testing a signed coefficient.
            predicted = f.mul(character,row['dQ'],p)
            check(f'corrected shadow equals 2dP p{p} z{z}',
                  predicted == f.mul(2*row['d'],row['P'],p))
            check(f'actual points p{p} z{z}', on_curve(row['P'],p) and on_curve(predicted,p))
            order = row['order_P']
            check(f'exact order p{p} z{z}', order is not None and
                  f.mul(order,row['P'],p) is None and
                  all(f.mul(order//ell,row['P'],p) is not None for ell in s.factorint(order)))
            odd_order = order
            while odd_order % 2 == 0:
                odd_order //= 2
            modulus = odd_order // gcd(odd_order,row['d'])
            row.update(ordered_prym_character=character,
                       corrected_shadow=predicted,
                       corrected_equals_2dP=True,
                       odd_coefficient_modulus=modulus)
            rows.append(row)
            accepted += 1
            if accepted == 3:
                break
    check('38 accepted ordinary irreducible specializations',len(rows)==38)
    check('13 distinct primes',len({r['p'] for r in rows})==13)
    mod = lcm(*(r['odd_coefficient_modulus'] for r in rows))
    check('combined odd modulus 176715',mod==176715)
    for p,z in ((19,1),(43,2),(67,1),(107,9)):
        row=next((r for r in rows if r['p']==p and r['z']==z),None)
        if row is None:
            row=next(r for r in rows if r['p']==p)
        n,total=direct_source_census(row['k'],p)
        check(f'independent source census p{p} z{row["z"]}',n==row['N_C'] and total==row['sum'])
    result={
       'scope':'Exact finite arithmetic; not a proof of a Ceresa specialization identity or c=2.',
       'rows':rows,
       'specializations':len(rows),
       'distinct_primes':sorted({r['p'] for r in rows}),
       'combined_odd_modulus':mod,
       'coefficient_interpretation':'If the geometric shadow and a dyadic coefficient c are proved, these tests imply c=2 modulo the listed odd moduli. No bound or equality for c is claimed.',
       'exact_assertions':len(checks),
       'checks':checks,
    }
    (ROOT/'frobenius_results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ('specializations','distinct_primes','combined_odd_modulus','exact_assertions')},indent=2))

if __name__=='__main__':
    main()
