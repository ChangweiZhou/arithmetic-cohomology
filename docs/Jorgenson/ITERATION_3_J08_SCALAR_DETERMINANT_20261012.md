# Jorgenson iteration 3 — J08 original arbitrary-tau scalar determinant

**Date:** 2026-10-12  
**Repository:** ChangweiZhou/arithmetic-cohomology  
**Branch:** `jorgenson/branch` (unchanged)  
**Constraint:** NO Lean/Lake compilation, tests, CI, Actions, or new branch.

This is a mathematical/source audit and proof-producer handoff.
All listed NEW sources are **UNCOMPILED Lean candidates**, not
kernel-certified facts. See `REMAINING_GAPS_LIVE.md` for the
cumulative table and append-only history.

## Reverse bisection of J08

```
Original raw Euclidean scalar determinant
  det' Delta_raw = b² |eta(tau)|⁴
    <- Z_raw'(0) = -2 log b - 4 log |eta(tau)|
       <- original RAW heat-Mellin scalar zeta equals
          b^s times the AREA-ONE theta zeta near s=0
          [pole-cleared analytic continuation, no desired-value field]
       <- area-one theta zeta derivative
          Z_area'(0) = -log b - 4 log |eta(tau)|
       <- actual entire theta Mellin finite part:
          F_b(1)-1 = gamma - log(4*pi) - log b
                     - 4 log |eta(tau)|
       <- original general-period FIRST Kronecker limit,
          original spectral index, exact heat scaling,
          complex-s Epstein/Gamma/Mellin identification
```

All these arrows now have explicit ORIGINAL-OBJECT source-level
mathematical producers. No such producer was accepted by the Lean
kernel during this iteration; correctness of tactics/imports remains
uncertified.

## Exact original normalization

Set `tau=a+i*b`, `b>0`, and

```
Q_tau(m,n) = (n-a*m)^2 + (b*m)^2,
E_tau(s)   = sum'_(m,n in Z²) Q_tau(m,n)^(-s)
             (zero origin excluded, Re(s)>1).
```

The original differentiated scalar Euclidean operator has

```
lambda_raw(m,n) = (4*pi²/b²) * Q_tau(m,n).
```

For normalized area, `g_area=g_raw/b` and
`lambda_area=b*lambda_raw`.

The literal normalized theta constructed from the original heat is

```
Theta_area(t)=sum_(m,n in Z²) exp(-pi*t*Q_tau(m,n)/b)
             = Heat_raw(b*t/(4*pi)).
```

Its completed Mellin `Lambda_area` therefore has the TRUE
spectral/Epstein identity

```
Lambda_area(s)=(pi/b)^(-s)*Gamma(s)*E_tau(s),
Re(s)>1.
```

The original Kronecker limit from J07 was

```
E_tau(s) - (pi/b)/(s-1)
 -> (2*pi/b)*(gamma-log(2*b)-2*log|eta(tau)|).
```

Differentiating the ACTUAL scale `(pi/b)^(-s) Gamma(s)` at one
gives the completed finite-part value

```
Lambda_area(s)-1/(s-1)
 -> gamma-log(4*pi)-log b-4*log|eta(tau)|.
```

The self-dual theta functional equation gives `F(0)=F(1)`
for the independently constructed entire regular part, hence

```
Z_area(s)=(4*pi)^(-s)
  * (s*F(s)-1-s/(1-s))/Gamma(s+1),
Z_area(0)=-1,
Z_area'(0)=-log b-4*log|eta(tau)|.
```

This value belongs to the AREA-ONE determinant
`det' Delta_area=b*|eta(tau)|⁴`, not the raw determinant.

The independently constructed **RAW** scalar heat zeta satisfies
`Z_raw(s)=b^s Z_area(s)` on `Re(s)>1`. To avoid wrongly equating
derivatives at zero merely from disjoint-domain formulas, the new
pole-cleared continuation source constructs holomorphic functions

```
C_raw(s)=(s-1)*Z_raw(s),
C_area(s)=(s-1)*Z_area(s),       for s!=1,
```

with explicit analytic formulas also valid at s=1. Both are
holomorphic on the connected open half-plane `Re(s)>-1`.
Their equality `C_raw(s)=b^s C_area(s)` for `Re(s)>1`
extends by the complex identity theorem. After cancellation
near zero, the genuine raw derivative is

```
Z_raw(0)=-1,
Z_raw'(0)=Z_area'(0)-log b
         =-2*log b-4*log|eta(tau)|,
det' Delta_raw=b²*|eta(tau)|⁴.
```

These are SOURCE THEOREMS about the old independently heat-defined
scalar zeta and determinant, not new eta-valued definitions.

## Eight new Lean source candidates

1. `ForwardEllipticOriginalEpsteinSpectralIndex.lean`
   — actual untwisted positive Fourier index bijection to punctured Z²,
   zero mode, real Epstein/spectral Dirichlet normalization.
2. `ForwardEllipticAreaOneMellinEpstein.lean`
   — real heat time dilation and arbitrary complex Re(s)>1
   raw scalar/area-theta Mellin bridge; real-s Epstein match.
3. `ForwardEllipticAreaOneMellinFinitePart.lean`
   — entire self-dual theta Mellin regular part, b-scaled complex
   Gamma derivative, independent original Kronecker finite part.
4. `ForwardEllipticAreaOneMellinFinitePartEta.lean`
   — exact log(4*pi), log(b), real eta normalization.
5. `ForwardEllipticAreaOneZetaDerivative.lean`
   — genuine area-one spectral zeta zero and derivative from theta;
   explicit area-one determinant in exponential-log form.
6. `ForwardEllipticPoleClearedContinuation.lean`
   — holomorphic pole clearance and analytic uniqueness matching
   the original RAW heat zeta to b^s times area-one theta near zero.
7. `ForwardEllipticRawScalarDeterminantEta.lean`
   — TRUE original RAW scalar zeta derivative and exact
   `b²*|eta(tau)|^4` determinant; eta norm positivity from
   genuine q-product.
8. `ForwardEllipticOriginalComplexEpstein.lean`
   — independently defined complex Epstein Dirichlet series with
   absolute convergence for Re(s)>1, original scalar Fourier and
   normalized theta Mellin identities on this full complex region.

A static read-only inspection of these eight sources found no
`sorry`, `admit`, newly declared `axiom` or declaration-name
duplicates within the set. The pinned Mathlib import file paths
spot-checked during this iteration exist. This is NOT Lean checking.

## Remaining gaps after iteration 3

**J08:** Mathematical SOURCE route for the original scalar
determinant now exists. It is not kernel certified. Metric/frame
identification with original spin and Quillen data is explicitly
NOT included in this scalar spectral endpoint.

**J09 — new leading elliptic mathematical cut:**
- Build the genuine index-two covering **Euclidean scalar operators**
  and match their original scalar heat/zeta determinants to the
  `b²|eta(tau)|^4` formula in each cover's correctly scaled
  lattice basis, NOT by treating a cover as the same area-one torus.
- Use the already authored `ForwardSpinCoverDeterminantRatio`
  to evaluate all three original twisted spin Fourier determinants.
- Identify each twisted Fourier/Floquet operator with the actual
  closed Dolbeault/Dirac spin graph and zero-mode/Quillen metric
  conventions. A Fourier determinant ratio alone is not yet this
  geometric comparison.

**J10:** Genuine genus-one `a(1)=0` in the ORIGINAL canonical
Faltings/Quillen/Serre frame, with exact factors of 2*pi.

**J11–J13:** Original compact nonseparating genus-two family,
proper/smooth gluing, integral A/B marking, normalized periods,
Fay shift and transported theta characteristic.

**J14:** Matched compact plumbing scalar/spin zeta asymptotics,
low eigenvalues and uniform heat traces.

**J15:** Actual determinant/theta-line and global canonical
Quillen/Faltings curvature/residue/Serre norm comparison.

**J16:** Genuine genus-zero spherical zeta derivatives and scale.

**J17:** One-node genus recurrence and final paper/DRR isometry.

For next iteration: begin at J09 using the PREEXISTING x/y/diagonal
`ForwardSpinCoverParityIndex`, `ForwardSpinCoverSpectralControl`,
`ForwardSpinCoverOriginalDirichlet`, and
`ForwardSpinCoverDeterminantRatio` sources. Do NOT duplicate
the now-staged scalar determinant work, do not claim J10 from J08,
and append a dated entry to `REMAINING_GAPS_LIVE.md` at the end.
