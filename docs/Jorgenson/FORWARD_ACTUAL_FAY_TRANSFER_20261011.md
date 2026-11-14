# Jorgenson forward iteration 10 — from model periods to perturbed actual periods

Date: 2026-10-11. Starting point: `jorgenson/forward-deligne-20261011@5bb6f0298ca685858b7c97da7a661c40aafce363`.
Source: Jorgenson's May 30, 2019 paper, Section 2, Proposition 2.2, Corollary 2.3, and Theorem 2.4. This is the forward agent's **genus-two, unshifted/nonvanishing theta** route. Reverse spectral/Mellin/Quillen files are left untouched.

## Concrete completed mathematical bridge

Consider the explicit nonseparating period model with

    B in C,  Im(B)=a>0
    c in C,  Im(c)=a*d
    w0 in C, Im(w0)=a*d^2+k0
    T>0, k=k0+T/(4*pi)>0
    wT=Re(w0)+i(Im(w0)+T/(4*pi)).

Write Omega_model=[[B,c],[c,wT]], and let the ACTUAL complex period matrix be

    Omega_actual = Omega_model + [[EB,Ec],[Ec,Ew]],
    max(|EB|,|Ec|,|Ew|) <= delta.

Let `lambda=a*k/(2*k+a*(1+2*d^2))` be the *constructed* Schur coercivity margin, and assume `delta>=0` and `4*delta<=lambda`. The old source's theorem `actualThetaPeriod_lipschitz` gives

    |Theta_2(Omega_actual)-Theta_2(Omega_model)| <= 2*pi*delta*K(lambda/2)

where `K(t)=sum_(m,n in Z) (m^2+n^2)exp(-pi*t*(m^2+n^2))` is actually constructed from Mathlib-summable functions, not supplied as a hypothesis. The earlier Fourier--Jacobi estimate gives

    |Theta_2(Omega_model)-theta(0,B)| <= e0(a,k),
    e0(a,k)=4 exp(-pi*k)/[(1-exp(-pi*a))*(1-exp(-3*pi*k))].

Therefore the actual theta error satisfies the fully explicit inequality

    |Theta_2(Omega_actual)-theta(0,B)| <= epsilon,
    epsilon = e0(a,k) + 2*pi*delta*K(lambda/2).               (A)

There is no assumption that the actual theta error converges or obeys (A); it is a conclusion from the raw entrywise complex period errors. The Lean source uses the original complex theta `perturbedThetaSummand` and the original Jacobi normal zero-mode, with an equality to `pinchingTerm`.

## Actual determinant, not the model determinant

Put r=Im(EB), s=Im(Ec), t=Im(Ew). The actual squared theta normalization uses

    D_actual=(a+r)*(a*d^2+k+t)-(a*d+s)^2,
    D_model=a*k>0.

The exact identity is

    D_actual-D_model=a*t+(a*d^2+k)*r-2*a*d*s+r*t-s^2.

The newly formalized algebraic budget is the *explicit* five-term expression

    bD=|a*t|+|(a*d^2+k)*r|+|2*a*d*s|+|r*t|+|s^2|.

It obeys |D_actual-D_model|<=bD, and, since the source error is <=delta,

    bD <= delta*(a*(1+|d|)^2+k)+2*delta^2.                 (B)

If `2*bD<=a*k`, then D_actual>0 and, by the existing Mathlib-backed small-error logarithm lemma,

    |log D_actual-log(a*k)|<= 2*bD/(a*k),
    |log sqrt(D_actual)-log sqrt(a*k)|<= bD/(a*k).         (C)

The bound (B) means that (C)'s smallness requirement can be verified solely from raw period coefficients and delta. This does NOT assume convergence of the determinant.

## Full normalized metric transfer, with first correction

Let `z0=theta(0,B) != 0`, `N0=sqrt(a)*|z0|^2`, and

    N_actual=sqrt(D_actual)*|Theta_2(Omega_actual)|^2,
    u=4*pi*k0/T.

Suppose additionally that `2*epsilon<=|z0|`, `2*bD<=a*k`, and `|u|<=1/2`. Then the preceding analytic estimates and the proved real log inequality `0<=u-log(1+u)<=2*u^2` give

    |-log N_actual + log N0 - (1/2)*log(4*pi/T) + 2*pi*k0/T|
      <= 4*epsilon/|z0| + bD/(a*k) + u^2.                (D)

This is a finite-T inequality with explicit error. Its proof does not require assuming a theta asymptotic, a metric comparison, or a determinant limit. It separates three effects: the genuine Fourier--Jacobi tail, the period perturbation, and the determinant correction.

For a genuine Fay plumbing family **if** one proves the still missing geometric estimates `EB,Ec,Ew=O(tau)` with `|tau|=exp(-T/2)`, then epsilon=O(exp(-T/4)) and bD/(a*k)=O(exp(-T/2)) (for fixed normalization and large T). Consequently (D) yields the leading log-log term and the first `-2*pi*k0/T` correction. The geometric statement is not proved by the new files.

## New Lean source (uncompiled)

* `ForwardFayDeterminant.lean`: exact five-term determinant budget, positivity, log error, sqrt-log error, and entrywise bound.
* `ForwardActualThetaTransfer.lean`: genuine actual-theta to normalization-theta bound and deduced nonvanishing.
* `ForwardActualThetaMetric.lean`: actual imaginary period determinant, actual squared theta norm, metric determinant-swap identity, and logarithmic metric bound.
* `ForwardActualPlumbing.lean`: finite-T actual-period first-correction consumer.

All four are small module additions to the existing forward branch, with no new axioms or `sorry` tactics. The runtime has no Lean/lake/Mathlib checkout and cannot reach GitHub directly. Therefore these are **source-level proof drafts, not Lean kernel-verified theorems**. They require focused compile and repair before integration.

## Checks

`fay_transfer_audit.py` produced 861 passing checks: one symbolic determinant identity; 90 each for actual determinant budget, complex theta transfer, determinant logarithm, combined normalized theta metric; plus 500 independent coefficient-error envelope tests. These are mathematical sanity checks, not substitutes for proof checking. All source files passed delimiter and import-path static checks. No GitHub Actions were used.

## Remaining critical path

1. Focused Lean compilation (and `#print axioms`) of the preexisting forward chain plus the four new modules; fix errors rather than adding further unverified wrappers.
2. Prove the actual Fay plumbing-period expansion for the geometric family and identify its marking with `B,c,w0`; do not assume the desired theta limit as input.
3. Extend `Fin 1 -> Z` to arbitrary transverse genus; attach the genuine theta characteristic and handle vanishing theta constants and separating nodes separately.
4. Only then export a kernel-verified Theorem 2.4 bridge to the reverse agent's `J1.theta`/`J2.4` proof frontier. Spectral, spin-cusp, Mellin and Quillen constructions remain reverse-owned.
