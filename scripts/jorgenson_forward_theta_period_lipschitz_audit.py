#!/usr/bin/env python3
"""Independent high-precision mathematical audit of the Jorgenson forward
complex-exponential and Z^2 Gaussian moment estimates.
This does NOT certify Lean elaboration/kernel correctness.
"""
import random
from mpmath import mp

mp.dps = 55
rng = random.Random(20261011)
counts = dict(exp_remainder=0, schur_margin=0, perturbation_term=0,
              lattice_moment=0, actual_theta_lipschitz=0, normalization=0)


def period_exponent(B, c, w, m, n):
    return mp.pi * 1j * (m*m*B + 2*m*n*c + n*n*w)


def f_theta(B, c, w, a, d, M=20, N=14):
    """Truncation around the dominating transverse shifted lattice center."""
    return mp.fsum(mp.exp(period_exponent(B, c, w, m, n))
                   for n in range(-N, N+1)
                   for m in range(round(-n*d)-M, round(-n*d)+M+1))


for i in range(120):
    a = mp.mpf(str(rng.uniform(0.75, 3.0)))
    d = mp.mpf(str(rng.uniform(-1.0, 1.0)))
    k = mp.mpf(str(rng.uniform(0.6, 3.5)))
    lam = a*k/(2*k+a*(1+2*d*d))
    delta = mp.mpf(str(rng.uniform(0, .20))) * lam
    B = mp.mpc(str(rng.uniform(-1.0, 1.0)), a)
    c = mp.mpc(str(rng.uniform(-1.0, 1.0)), a*d)
    w = mp.mpc(str(rng.uniform(-1.0, 1.0)), a*d*d+k)
    errs = [mp.mpc(str(rng.uniform(-1,1)),str(rng.uniform(-1,1))) for j in range(3)]
    errs = [z*delta/max(1, abs(z)) for z in errs]
    eb,ec,ew=errs
    assert max(map(abs, errs)) <= delta + mp.mpf('1e-48')
    for j in range(3):
        m,n = rng.randrange(-8,9),rng.randrange(-8,9)
        Q=mp.mpf(m*m+n*n)
        oldz=period_exponent(B,c,w,m,n)
        dz=period_exponent(eb,ec,ew,m,n)
        assert -mp.re(oldz) >= mp.pi * lam * Q - mp.mpf('1e-48')
        assert abs(dz)<=2*mp.pi*delta*Q+mp.mpf('1e-48')
        counts['schur_margin'] += 1
        direct=abs(mp.exp(oldz+dz)-mp.exp(oldz))
        if Q:
            assert direct <= 2*mp.pi*delta*Q * mp.exp(-mp.pi*lam*Q/2) + mp.mpf('1e-48')
        else:
            assert direct < mp.mpf('1e-48')
        counts['perturbation_term'] += 1
        # The unrestricted exponential-series inequality used in Mathlib.
        assert abs(mp.exp(dz)-1)<=abs(dz)*mp.exp(abs(dz))+mp.mpf('1e-48')
        counts['exp_remainder'] += 1
    q=mp.exp(-mp.pi*lam/2)
    K=4*q*(1+q)**2/(1-q)**4
    summ=mp.fsum((m*m+n*n)*mp.exp(-mp.pi*lam*(m*m+n*n)/2)
                 for m in range(-20,21) for n in range(-20,21))
    assert summ<=K+mp.mpf('1e-48')
    # K is the geometric envelope obtained using m**2 >= abs(m),
    # not the exact Gaussian moment (they are generally unequal).
    counts['lattice_moment'] += 1
    oldTheta=f_theta(B,c,w,a,d)
    newTheta=f_theta(B+eb,c+ec,w+ew,a,d)
    rhs=2*mp.pi*delta*K
    # The computed finite partial sums approximate the infinite theta
    # sums with a far smaller truncated tail than the bound tested here.
    assert abs(newTheta-oldTheta)<=rhs+mp.mpf('1e-40')
    counts['actual_theta_lipschitz'] += 1
    # Test that a period perturbation does not spoil positivity of Im Omega.
    A=mp.matrix([[mp.im(B+eb),mp.im(c+ec)],[mp.im(c+ec),mp.im(w+ew)]])
    assert A[0,0]>0 and mp.det(A)>0
    counts['normalization'] += 1

print('PASS',counts,'TOTAL',sum(counts.values()))
