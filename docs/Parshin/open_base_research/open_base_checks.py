#!/usr/bin/env python3
"""Regressions for the open-base S-adic note; not a proof or Lean certificate.

Exact checks use Fraction and modular arithmetic. Theta checks use mpmath
at 70 decimal digits with an explicit tail bound for the truncated series.
Run: python open_base_checks.py [output.json]
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
import json
import sys
import mpmath as mp

mp.mp.dps = 70
TOL = mp.mpf('1e-55')
counts: dict[str, int] = {}
errors: list[mp.mpf] = []
max_tail = mp.mpf(0)


def tick(name: str) -> None:
    counts[name] = counts.get(name, 0) + 1


def close(a: mp.mpf, b: mp.mpf) -> None:
    err = abs(a-b) / max(mp.mpf(1), abs(a), abs(b))
    errors.append(err)
    if err > TOL:
        raise AssertionError((mp.nstr(a, 25), mp.nstr(b, 25), mp.nstr(err, 8)))


def theta_raw(x: mp.mpf) -> mp.mpf:
    """sum exp(-pi*x*k^2), direct summation only, x > 0."""
    global max_tail
    if x <= 0:
        raise ValueError('positive x required')
    a = mp.pi*x
    n = int(mp.ceil(mp.sqrt(170/a)))+2
    # k=(n+1)+j gives k^2 >= (n+1)^2+(2n+3)j.
    tail = 2*mp.exp(-a*(n+1)**2)/(1-mp.exp(-a*(2*n+3)))
    max_tail = max(max_tail, tail)
    if tail > TOL*mp.mpf('0.001'):
        raise AssertionError('tail too large')
    return 1+2*mp.fsum(mp.exp(-a*k*k) for k in range(1, n+1))


def theta(x: mp.mpf) -> mp.mpf:
    """Fast evaluation; direct sums also independently cross-check Poisson."""
    return theta_raw(x) if x >= 1 else theta_raw(1/x)/mp.sqrt(x)


# Exact CRT: principal parts at two primes are represented by one S-integer.
for p, q in ((2,3), (2,5), (3,5)):
    for n, m in product(range(1,4), repeat=2):
        pn, qm = p**n, q**m
        for a, b in product((0,1,2,7), repeat=2):
            # x=c/(p^n q^m), c=a*q^m mod p^n, c=b*p^n mod q^m.
            u, v = (a*qm)%pn, (b*pn)%qm
            c = (u + pn*(((v-u)*pow(pn,-1,qm))%qm))%(pn*qm)
            x = Fraction(c,pn*qm)
            assert (x-Fraction(a,pn)).denominator%p != 0
            assert (x-Fraction(b,qm)).denominator%q != 0
            tick('exact_principal_part_CRT')

# Finite approximations of (R x Z_p)/Z -> lim R/p^n Z,
# [(x,z)] |-> x-z_n mod p^n. These verify compatibility and diagonal invariance.
for p in (2,3,5,7):
    for x in (Fraction(0),Fraction(1,3),Fraction(-7,4)):
        for z in (0,1,17,103):
            for n in range(1,6):
                zn, zp = z%(p**n), z%(p**(n+1))
                assert (Fraction(zp-zn,p**n)).denominator == 1
                for k in (-2,3):
                    zshift=(z+k)%(p**n)
                    assert ((x+k-zshift)-(x-zn))/p**n in range(-1000,1001)
                tick('exact_torus_transition')

# Torsion at inverted primes disappears under localization. The inverse tower
# Z/m --N--> Z/m stabilizes on the prime-to-N component.
for N in (2,3,6,10):
    for m in range(1,51):
        residual=m
        while gcd(residual,N)>1:
            residual//=gcd(residual,N)
        image={(pow(N,60,m)*x)%m for x in range(m)}
        assert len(image)==residual
        tick('exact_torsion_localization')

# Independent direct-series checks of Poisson, and finite-index complement.
for p in (2,3,5):
    for n in range(4):
        for c0 in ('0.7','1','1.9'):
            c=mp.mpf(c0)
            for t0 in ('0.4','1','2.3'):
                t=mp.mpf(t0); scale=c*p**n
                trace=theta_raw(t/(scale*scale))
                rhs=scale/mp.sqrt(t)*theta_raw(scale*scale/t)
                close(trace,rhs)
                tick('direct_theta_Poisson')
                # This finite-level trace is the heat trace on R/(c p^n Z).
                fp=mp.log(trace)-n*mp.log(p)
                correction=mp.log(theta_raw(scale*scale/t))
                close(fp,mp.log(c)-mp.log(t)/2+correction)
                tick('finite_part_identity')
                primal=mp.log(theta(t/(scale*scale)))-mp.log(theta(t/(c*c)))
                dual=mp.log(theta(c*c/t))-mp.log(theta(scale*scale/t))
                close(primal+dual,n*mp.log(p))
                tick('dual_cutoff_complement')

# Exact Euler slope checked numerically in the existing associated-graded
# three-channel formulas, allowing nontrivial A and F metrics.
for p,g,n in product((2,3,5),(1,2,3),range(5)):
    a=mp.mpf('1.2'); f=mp.mpf('0.8'); qn=mp.mpf(p)**n
    h0=mp.log(theta((a*qn)**2))
    h1=mp.log(theta(1/(a*qn)**2))+g*mp.log(theta((f*qn)**2))
    h2=g*mp.log(theta(1/(f*qn)**2))
    chi=h0-h1+h2
    chi0=-mp.log(a)+g*mp.log(f)
    close(chi,chi0+(g-1)*n*mp.log(p))
    tick('theta_Euler_slope')

# Divergence evidence and normalization dependence: not the analytic proof.
examples=[]
for n in range(7):
    p=5; c=mp.mpf(1); t=mp.mpf(1)
    logtrace=mp.log(theta(t/(c*p**n)**2))
    examples.append({'n':n,'log_trace':mp.nstr(logtrace,20),
                     'log_trace_minus_n_log_p':mp.nstr(logtrace-n*mp.log(p),20)})

result={
    'status':'all_checks_passed',
    'scope':'Finite exact regressions and 70-digit theta spot checks, not Lean or interval certification',
    'counts':counts,
    'total_cases':sum(counts.values()),
    'maximum_relative_numerical_residual':mp.nstr(max(errors),8),
    'maximum_direct_series_tail_bound':mp.nstr(max_tail,8),
    'p5_unit_lattice_trace_examples':examples,
    'script_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
}
out=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('verification_summary.json')
out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
