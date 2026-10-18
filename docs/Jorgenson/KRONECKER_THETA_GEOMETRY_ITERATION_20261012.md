# Jorgenson targeted iteration: Kronecker row, genuine theta descent, genus-two charts

Date: 2026-10-12. Worktree target: existing `jorgenson/branch`. No
new branch, Lean/Lake compilation, GitHub Actions request or audit run
in this iteration. All modules listed as NEW here are **uncompiled
source-level candidates**, not accepted Lean kernel proofs. The
independently checked pre-existing square spectral Dirichlet producer
and its receipt remain the established baseline.

## 1. Actual spectral determinant: exactly one special-value cut

Pre-existing checked API: `ForwardSquareSpectralZetaDirichlet`
identifies the positive Fourier spectrum of the original square complex
torus with the constructed regularized Mellin zeta for Re(s)>1. This
includes the `4*pi` Mellin factor and one excluded harmonic zero mode.

Extended `ForwardSquareMellinDerivative` with Mathlib's **actual**
`Complex.hasDerivAt_Gamma_one`. The source now derives, rather than
prescribes, the derivative and corresponding determinant expression:

```
Z_sq'(0) = F(1)-1 - EulerGamma + log(4*pi),
det'_sq = exp(EulerGamma-log(4*pi)-(F(1)-1)).
```

Here `F` is the entire part of the actual square-theta completed
Mellin function. The Euler constant is the actual Mathlib constant,
not a free field. This file is uncompiled.

A genuine new route towards evaluating `F(1)-1` was staged from the
earlier **inactive** source snapshots, without creating conditional
constant-records:

- `ForwardKroneckerRowKernel` and `ForwardKroneckerRowIntegral`:
  Gaussian/Gamma double integral and genuine continuum row for p>1/2
- `ForwardKroneckerGammaFactor`: actual gamma-factor value 2*pi and
  derivative -4*pi*log(2) at p=1
- `ForwardKroneckerRationalRow`: cotangent Mittag-Leffler summation
  for the genuine one-dimensional reciprocal-quadratic row
- `ForwardKroneckerMonotoneError`: finite sum/integral comparison
  passing to an infinite-row residual bound
- `ForwardKroneckerRowRemainder`: newly combines the genuine cotangent
  row with its continuum subtraction
- `ForwardDedekindEtaLogProduct`: the genuine eta q-product from
  Mathlib, with its absolutely summable logarithmic norm

For real m>0 and q_m=exp(-2*pi*m), the exact row equation now targeted
by `ForwardKroneckerRowRemainder` is

```
sum_(n in Z) 1/(m^2+n^2) - integral_(R) dx/(m^2+x^2)
  = 2*pi*q_m/[m*(1-q_m)].
```

This is an equation for an ordinary absolutely convergent row
(`m>0`). It does not assume a spectral determinant.

## 2. Remaining genuine Kronecker limit derivation

For real s>1 define the square Epstein series

```
E(s) = sum_(m,n) != (0,0) (m^2+n^2)^(-s)
C(s) = sqrt(pi)*Gamma(s-1/2)/Gamma(s)
R_m(s) = sum_(n in Z) (m^2+n^2)^(-s)
         - C(s)*m^(1-2s),     m>=1.
```

The concrete summation/continuum decomposition to prove is

```
E(s) = 2*zeta_R(2s)+2*C(s)*zeta_R(2s-1)+2*sum_(m>=1) R_m(s).
```

At s=1, the cotangent row establishes

```
R_m(1)=2*pi/[m*(exp(2*pi*m)-1)].
```

The monotone sum/integral estimate should yield
`|R_m(s)| <= m^(-2s)` for real s in a fixed interval around one
with lower endpoint >1/2. That supplies a **summable majorant** and
permits taking s -> 1 in the actual residual series. This
neighborhood-of-one domination and the full decomposition are
NOT YET proved in Lean and should not be bypassed by a finite-part
hypothesis.

The real-analytic consequence, once these producers are proved, is
the precise finite part

```
FP_(s=1) E(s)
  = pi^2/3 + 2*pi*EulerGamma - 2*pi*log(2)
     + 4*pi*sum_(m>=1) 1/[m*(exp(2*pi*m)-1)].
```

Writing q=exp(-2*pi), the remaining genuine log-series/Fubini identity is

```
sum_(m>=1) q^m/[m*(1-q^m)]
  = -sum_(n>=1) log(1-q^n)
  = -log|eta(i)| - pi/12.
```

The actual eta log-product source supplies the last product
normalization, **not yet the Lambert-series equality**. Combining
the displayed identities gives, with no untracked factors,

```
FP_(s=1) E(s) = 2*pi*(EulerGamma-log(2)-2*log|eta(i)|)
F(1)-1 = EulerGamma - log(4*pi) - 4*log|eta(i)|
Z_sq'(0) = -4*log|eta(i)|
det'(Delta_sq) = |eta(i)|^4.
```

These four identities are verified mathematically from the stated
prerequisites but are NOT claimed as Lean-proved. Direct numerical
independent agreement:

```
eta(i)               ~ 0.7682254223260566590025942
F(1)-1               ~ -0.8991203010720860017546107
Z_sq'(0)             ~ 1.054688280995671930616769
FP_(s=1) E(s)        ~ 2.584981759579253217065894
```

The square `det'` above uses eigenvalues
`4*pi^2*(m^2+n^2)`; for paper-level elliptic normalization still
check the scalar-versus-Dolbeault Laplacian, raw/area-one metric and
the theta-characteristic and zero-mode contributions.

## 3. Actual compact-family geometry

Existing smoothing is unchanged:

```
C_t : y^2 = (x^2-t)(1-x^2)(4-x^2).
u=1/x, w=y/x^3.
w^2=(1-t*u^2)(u^2-1)(4*u^2-1).
```

New `ForwardHyperellipticHolomorphicDifferentials` gives the exact
chart transition and canonical differential coefficients

```
dx/y     = -u du/w,
x dx/y   = -du/w.
```

Both are regular at the two points above infinity, `(u,w)=(0,±1)`.
An extension to `ForwardHyperellipticAffineJacobian` shows
`sexticFormalDerivative(t,x) != 0 OR 2*y != 0` on the affine smooth
fibres (for t away from 0,1,4). It also verifies the nonzero derivative
needed to make `dx/y` regular at finite ramification points.

These are concrete original-family equations, not a theorem that the
compact analytic family and canonical bundle have been fully built.
Remaining geometric cut: actual proper chart gluing, implicit analytic
local coordinates at branch points, a global symplectic marking,
normalized periods and the transported even spin characteristic.
The checked arbitrary-genus one-node theta Gaussian estimates still
cannot be applied directly without that identification.

## 4. Curvature and theta-line descent

`ForwardOriginalJacobiThetaMetricDescent` uses Mathlib's **actual**
`jacobiTheta₂_add_left` and `jacobiTheta₂_add_left'`, not an assumed
theta transformation. For Im(tau)>0, it derives lattice invariance of

```
h(z,tau)=sqrt(Im tau)*exp(-2*pi*(Im z)^2/Im tau)
                  *|jacobiTheta2(z,tau)|^2
```

under `z -> z+m+n*tau` for all integers m,n. This nails down
the genuine genus-one theta-squared Gaussian automorphy factor and
is a necessary geometric descent identity.

It does **not** identify a genus-g determinant-of-cohomology line
with the theta line, construct Faltings' metric, compute the Quillen
local-index curvature for that determinant line, or determine the
constant ratio by a residue/Serre-duality frame. Those are the
remaining original-object tasks; a scalar `MetricRelations` record
cannot replace any of them.

## 5. Next minimal proof cuts

1. Finish the real-row residual uniform domination, Lambert q-series
   reindexing, and square Kronecker finite-part limit; import the
   actual eta and Gamma special-value producers, without an assumed
   determinant constant.
2. Extend the explicit canonical differential chart data to a
   genuine compact family with fixed integral A/B cycles, period
   asymptotics and spin-characteristic transport. Do not confuse the
   elliptic quotient 2-isogeny period with the genus-two period.
3. Promote theta metric descent to the original Picard/theta line
   with Quillen curvature; compare with the independent genuine
   Faltings Green/residue metric and normalize on an actual fibre.
