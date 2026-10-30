#!/usr/bin/env python3
"""Reproducible numerical tests for elliptic Gaussian extension defects.

Dependency: mpmath (pip install mpmath).
Run: python elliptic_theta_checks.py [--output results.json]
The mathematical formulas and truncation estimates are proved in the memo.
These high-precision checks are NOT Lean proofs or interval-arithmetic certificates.
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
from fractions import Fraction
from math import factorial
import mpmath as mp

mp.mp.dps = 90
N = 16


def theta(a: mp.mpf, n: int = N) -> mp.mpf:
    if a <= 0:
        raise ValueError("The Gaussian parameter must be positive.")
    return 1 + 2 * mp.fsum(mp.exp(-mp.pi * a * k*k) for k in range(1, n+1))


def theta_tail(a: mp.mpf, n: int = N) -> mp.mpf:
    """Analytic upper bound for the omitted two-sided theta tail."""
    return 2 * mp.exp(-mp.pi*a*(n+1)**2) / (-mp.expm1(-mp.pi*a*(2*n+3)))


def elliptic_beta(x: mp.mpf, y: mp.mpf, t: mp.mpf = mp.mpf(1)) -> dict:
    if y <= 0 or t <= 0:
        raise ValueError("y and t must be positive.")
    a, b = y/t, y*t
    ta, tb = theta(a), theta(b)
    # 1 - normalized Fourier sum; this avoids subtraction of numbers near 1.
    deficit = 4 * mp.fsum(
        mp.exp(-mp.pi*(a*k*k+b*j*j)) * (1-mp.cos(2*mp.pi*k*j*x))
        for k in range(1, N+1) for j in range(1, N+1)
    ) / (ta*tb)
    beta = -mp.log1p(-deficit)
    p_a, p_b = 1-1/ta, 1-1/tb
    bound = -mp.log1p(-2*p_a*p_b) if 2*p_a*p_b < 1 else mp.inf
    xred = x-mp.nint(x)
    size_bound = mp.log1p((xred/y)**2)/2
    ra, rb = theta_tail(a), theta_tail(b)
    product_tail = ta*rb + tb*ra + ra*rb
    # Bound the exact deficit's difference from the finite-sum deficit.
    deficit_error = 4*product_tail/(ta*tb)
    beta_error = deficit_error/(1-deficit-deficit_error)
    return dict(x=x,y=y,t=t,beta=beta,two_tail_bound=bound,
                logdet_size_bound=size_bound,
                leading_cusp=4*(1-mp.cos(2*mp.pi*x))*mp.exp(-2*mp.pi*y),
                truncation_beta_error_bound=beta_error)


def primal_beta(x: mp.mpf,y: mp.mpf,t: mp.mpf) -> mp.mpf:
    """Independent primal sum, with a larger cutoff for its wide Gaussian."""
    mmax = int(mp.ceil(mp.sqrt(100*mp.log(10)*y/(mp.pi*t))+abs(x)*N+4))
    e = mp.fsum(mp.exp(-mp.pi*t*((m+x*n)**2/y+y*n*n))
                for n in range(-N,N+1) for m in range(-mmax,mmax+1))
    tn = theta(t/y, max(mmax,N))
    tw = theta(t*y)
    return mp.log(tn)+mp.log(tw)-mp.log(e)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path, default=Path('elliptic_theta_results.json'))
    args = parser.parse_args()
    ys = [mp.sqrt(3)/2, mp.mpf(1),mp.mpf(2),mp.mpf(4),mp.mpf(8)]
    xs = [mp.mpf(0),mp.mpf('0.125'),mp.mpf('0.25'),mp.mpf('0.5')]
    ts = [mp.mpf('0.5'),mp.mpf(1),mp.mpf(2)]
    grid=[]
    for y in ys:
        for x in xs:
            for t in ts:
                row=elliptic_beta(x,y,t)
                assert row['beta'] >= -mp.mpf('1e-80')
                assert row['beta'] <= row['two_tail_bound']+mp.mpf('1e-80')
                assert row['beta'] <= row['logdet_size_bound']+mp.mpf('1e-80')
                assert abs(row['beta']-elliptic_beta(x,y,1/t)['beta']) < mp.mpf('1e-80')
                assert abs(row['beta']-elliptic_beta(x+1,y,t)['beta']) < mp.mpf('1e-80')
                grid.append(row)
    table=[]
    for y in ys:
        row=elliptic_beta(mp.mpf('0.5'),y)
        row['primal_beta']=primal_beta(row['x'],y,mp.mpf(1))
        row['primal_fourier_difference']=abs(row['primal_beta']-row['beta'])
        assert row['primal_fourier_difference'] < mp.mpf('1e-75')
        table.append(row)
    def encode(row):
        return {key:mp.nstr(value,45) for key,value in row.items()}
    # Exact rational certificate for beta < 0.028, using pi > 3.14,
    # sqrt(3)/2 > 0.866, exp(u) >= its positive Taylor polynomial,
    # and -log(1-u) <= u/(1-u). This part uses no floating-point arithmetic.
    lower_exponent = Fraction(314,100)*Fraction(866,1000)
    exp_lower = sum(lower_exponent**k/Fraction(factorial(k)) for k in range(21))
    a_upper = 1/exp_lower
    tail_upper = 2*a_upper/(1-a_upper**3)
    p_upper = tail_upper/(1+tail_upper)
    u_upper = 2*p_upper*p_upper
    rational_bound = u_upper/(1-u_upper)
    assert Fraction(866,1000)**2 < Fraction(3,4)
    assert rational_bound < Fraction(28,1000)
    result={
        'rational_uniform_certificate': {
            'assumed_standard_constant_bound':'pi > 3.14',
            'sqrt_bound_checked_exactly':'(0.866)^2 < 3/4',
            'method':'positive exp Taylor polynomial degree 20; geometric theta tail; -log(1-u)<=u/(1-u)',
            'bound_numerator':str(rational_bound.numerator),
            'bound_denominator':str(rational_bound.denominator),
            'bound_approximately':float(rational_bound),
            'strictly_less_than_0_028_checked_exactly':True
        },
        'status':'High-precision numerical checks only; no Lean or interval certification',
        'precision_digits':mp.mp.dps,'fourier_cutoff':N,
        'grid_points':len(grid),'x_half_table':[encode(r) for r in table],
        'uniform_t1_bound_for_y_ge_sqrt3_over2':mp.nstr(table[0]['two_tail_bound'],45),
        'max_analytic_truncation_beta_error_bound':mp.nstr(max(r['truncation_beta_error_bound'] for r in grid),45),
        'grid':[encode(r) for r in grid]
    }
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(f'Passed {len(grid)} grid points; 5 independent primal/Fourier checks.')
    for row in table:
        print('y=',mp.nstr(row['y'],10),'beta=',mp.nstr(row['beta'],12),
              'bound=',mp.nstr(row['two_tail_bound'],12))
    print('Maximum analytic truncation bound:',result['max_analytic_truncation_beta_error_bound'])

if __name__=='__main__':
    main()