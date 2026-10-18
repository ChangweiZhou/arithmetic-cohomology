# Jorgenson forward — an actual genus-two smoothing with a produced normalized period logarithm

**Date:** 2026-10-11. **Target:** the corrected single-nonseparating-node specialization of Jorgenson's Theorem 2.4. **Starting forward head:** `ea49bfe1ff576d64a375b4c5a67887ca3e3f02c7`.

## 1. Why this is new relative to the previous forward branch

The previous forward work constructed the *limiting* third-kind differential on a two-pointed elliptic normalization by theta ratios, and constructed a separate theta-norm consumer conditioned on an entrywise Fay period expansion. The missing producer was a **globally A-normalized family of holomorphic differentials on actual smooth genus-two curves**, including the logarithmic B-period and its error. Here we produce such a family explicitly for one positive-genus-normalization smoothing, using hyperelliptic integrals. This neither assumes nor proves the *general* Fay theorem.

## 2. Genuine genus-two family and its elliptic central normalization

For `0<t<1/16`, take the smooth compactification of

    C_t : y^2 = (x^2-t)(1-x^2)(4-x^2).

The six branch points `±sqrt(t), ±1, ±2` are distinct, so `C_t` has genus 2. At `t=0` there is one ordinary double point `(x,y)=(0,0)`:

    y^2 - x^2(1-x^2)(4-x^2)
      = (y-2x)(y+2x)+x^4(5-x^2).

Its normalization is the elliptic curve

    E : v^2 = (1-x^2)(4-x^2),   (x,v) -> (x,xv),

with the two preimages `P+=(0,2)`, `P-=(0,-2)`. The Lean algebraic source proves the factorization, normalization-map identity, marked preimages, and even symmetry. Genus and smooth compactification still require formal algebraic geometry.

On the actual smooth `C_t`, the globally defined holomorphic forms are

    omega_0 = dx/y,    omega_1 = x dx/y.

## 3. Concrete A-periods and globally normalized differentials

Choose A0 surrounding the central cut `[-sqrt(t),sqrt(t)]` and A1 surrounding the right cut `[1,2]`. Orient them so that

    alpha(t) = int_A0 omega_0
             = 2i ∫_{-pi/2}^{pi/2} [f(sqrt(t) sin(theta))]^-1/2 dtheta,

    int_A0 omega_1 = 0                     (EXACTLY, by oddness),

    beta(t) = int_A1 omega_0
            = -2i ∫_0^{pi/2} [X(theta) sqrt(X(theta)^2-t)]^-1 dtheta,

    gamma(t) = int_A1 omega_1
             = -2i ∫_0^{pi/2} [X(theta)^2-t]^-1/2 dtheta,

    X(theta)=sqrt(1+3 sin(theta)^2),  f(x)=(1-x^2)(4-x^2).

For `0<t<1/16`, `alpha` and `gamma` are nonzero imaginary periods. The A-period matrix of `(omega_0,omega_1)` is `[[alpha,0],[beta,gamma]]` and its EXACT inverse normalization is

    eta_van = (omega_0-(beta/gamma)omega_1)/alpha,
    eta_ell = omega_1/gamma.

Therefore `int_Ai eta_j = delta_ij` **for every t**, not just to leading order. This is a genuinely global normalized holomorphic basis on the explicit smooth genus-two family. The Lean source defines the real period integrals, proves integrand parity and its zero integral, and proves the triangular A-normalization algebra; identifying those real integrals with homology cycles as a Lean manifold/path-integral statement remains open.

For `t→0`, set `K(-3)=∫_0^{pi/2}(1+3 sin^2(theta))^-1/2 dtheta`. Then

    alpha(0)=i*pi,   beta(0)=-i*pi/2,
    gamma(0)=-2i*K(-3),   beta(0)/gamma(0)=pi/[4 K(-3)].

The normalized vanishing form tends on the punctured elliptic normalization to

    eta_van(0) = [dx/(xv) - (pi/(4 K(-3))) dx/v] / (i*pi).

Its residues at P± are `±1/(2*pi*i)`, and the surviving A-period vanishes EXACTLY. The surviving differential tends to `eta_ell(0)=dx/(v*gamma(0))`, with A1-period 1.

There is an elementary explicit bound on `alpha(t)`: for `|x|≤1/4`,

    |1/sqrt(f(x)) - 1/2| ≤ x^2.

It follows that `|alpha(t)-i*pi| ≤ pi*t` for `0<t<1/16`, proving nonvanishing and its linear convergence rate.

## 4. The actual B0-period and its logarithmic coefficient

A B-cycle dual to the vanishing central A-cut can be taken across the real gap `sqrt(t)<x<1` with orientations chosen for positive period imaginary part. Its normalized period is the explicit complete Abelian integral

    Omega_22(t) = -[2/alpha(t)] [I0(t) - (beta(t)/gamma(t)) I1(t)],

    I0(t)=∫_{sqrt(t)}^1 dx/[sqrt(x^2-t)*sqrt(f(x))],
    I1(t)=∫_{sqrt(t)}^1 x dx/[sqrt(x^2-t)*sqrt(f(x))].

Set `eps=1/4` and write `I0(t)=J_eps(t)+outer_eps(t)`. On the collar, put `g(x)=1/sqrt(f(x))`, `g(x)=1/2+h(x)`, with `|h(x)|≤x^2`. The substitution `x=sqrt(t) cosh(u)` gives

    J_eps(t) = ∫_0^{arcosh(eps/sqrt(t))} g(sqrt(t)cosh(u)) du.

The constant term proves `J_eps(t)=-log(t)/4+C_eps+O(t|log(t)|)`; a direct quantitative estimate, valid for `0<t<eps^2/2`, is

    |J_eps(t)+log(t)/4-C_eps|
      ≤ t/(2 eps^2) + t[1+arcosh(eps/sqrt(t))/2],

    C_eps=(1/2)log(2eps)+∫_0^eps [g(x)-1/2]/x dx.

This alone gives the correct leading logarithmic coefficient, without invoking Fay's theorem.

## 5. Crucial improvement: cancellation of the apparent `t log t` remainder

There is a stronger **analytic** exact factorization. The even function `g` has a convergent series on `|x|<1`:

    g(x) = Σ_{n≥0} c_n x^(2n),   c_0=1/2, c_1=5/16.

Put `b_n=binom(2n,n)/4^n`. Then the A-period above is the convergent series

    alpha(t)=2*pi*i*Σ_{n≥0} c_n b_n t^n.

For each collar monomial,

    ∫_{sqrt(t)}^eps x^(2n)/sqrt(x^2-t) dx
        = t^n ∫_0^L cosh(u)^(2n) du,
        L=arcosh(eps/sqrt(t)).

By the exact finite binomial identity

    cosh(u)^(2n) = b_n + (2/4^n) Σ_{j=1}^n binom(2n,n-j) cosh(2ju),

only the constant Fourier coefficient contributes a logarithm. Since

    L = -log(t)/2 + log(eps+sqrt(eps^2-t)),

we obtain, after summing the convergent series on `|t|<rho<eps^2`,

    I0(t) = -[alpha(t)/(4*pi*i)] log(t) + H(t),

where **H is holomorphic at t=0**. The nonconstant hyperbolic terms have only nonnegative integer powers of t, because `j≤n`; the integral outside `[sqrt(t),eps]` is analytic by uniform binomial expansion for x≥eps and integrability at x=1.

Independently `beta(t), gamma(t)` are holomorphic at 0, `gamma(0)≠0`, and

    I1(t)=∫_0^(pi/2) [4-t-(1-t)sin(theta)^2]^-1/2 dtheta

is holomorphic near 0. Consequently the normalized B-period satisfies the **exact analytic splitting**

    Omega_22(t)= [log(t)/(2*pi*i)] + C(t),

    C(t) = -[2/alpha(t)] [H(t) - (beta(t)/gamma(t)) I1(t)],

with `C(t)` holomorphic at t=0. In particular,

    Omega_22(t) = log(t)/(2*pi*i) + C(0) + O(t).

This proves the desired Fay-type remainder `O(t)` for the **specific genuine hyperelliptic family**; it is stronger than the first crude bound `O(t|log t|)`. The cancellation comes from the exact global A-normalization, not from a hidden period-matrix hypothesis.

For the above cycle orientations, the regular limit evaluates numerically to

    C(0) = 0.09620674350089701445... * i.

With `T=-log(t^2)` (real t>0), the normal imaginary-period growth is `T/(4*pi)` and the earlier Schur/theta machinery applies once the remaining period entries and their cycle choices are certified.

## 6. Explicit limiting elliptic period and positive theta constant

For compatible elliptic homology orientations, `A1_E=-2i K(-3)` and `B1_E=2 K(1/4)`, giving the elliptic period ratio

    Omega_E=i*K(1/4)/K(-3) = 1.5634019226961... * i.

As `Im Omega_E>0` and `Omega_E` is purely imaginary, its zero-characteristic theta constant is strictly positive (each integer Gaussian summand is positive). There is no theta-null obstruction in this one-family, zero-characteristic case. The other entries of the genus-two period matrix come from cycles avoiding the collar or from the regular integral `I1(t)`, hence have analytic limits. The Riemann bilinear relations identify the symmetric off-diagonal entry.

Subject to the standard hyperelliptic homology-cycle identification (not yet encoded in Lean), these inputs and the already developed **actual convergent theta-series** estimates yield the corrected one-nonseparating-node Theorem 2.4 asymptotic for this particular genus-two family:

    -log ||theta||^2(0,Omega_t)
       = (1/2)log(4*pi/T) - log ||theta||^2(0,Omega_E) + o(1),
       T=-log(t^2).

The **general arbitrary-node Theorem 2.4 as printed is false** for separating nodes; see `THEOREM24_SEPARATING_COUNTEREXAMPLE_20261011.md`. No general Fay theorem, characteristic transport, or theta-null treatment is claimed here.

## 7. Verification and remaining formalization work

- New `ForwardHyperellipticNodalGeometry.lean`: actual algebraic smoothing, nodal tangent cone, elliptic normalization, and limiting third-kind numerator.
- New `ForwardHyperellipticAPeriods.lean`: genuine real integral definitions for the A-periods, exact vanishing of the odd cut integral, explicit A-basis normalization, residue algebra.
- `hyperelliptic_plumbing_audit.py` passed **926** checks: SymPy exact polynomial/normalization identities, mpmath A-period limits, exact matrix normalization, outer periods, local B logarithmic error, binomial central coefficients, and 70 complete B-period `O(t)` tests.
- These are **UNCOMPILED Lean theorem drafts**. The bounded holomorphic-series argument for `I0` and the B-cycle/homology identification are mathematical proofs, not yet Lean declarations. They must be formalized before the branch can claim a certified Theorem 2.4, and existing forward analytic modules also require compilation.
- No GitHub Actions run; no main/reverse changes. No `sorry` or axiom added.

**Next step:** formalize `cosh^(2n)` central Fourier coefficient and the summed holomorphic remainder `H(t)` (a true analytic *producer*), certify the A/B cut cycles and full symmetric period matrix, then join `ForwardActualPlumbing` and compile. This is now an explicit attainable positive-genus example rather than the general unsolved differential-matching problem.
