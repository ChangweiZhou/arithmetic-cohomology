# Jorgenson iteration — Kronecker real-row continuity and genuine finite part

Date: 2026-10-12. Target: existing `jorgenson/branch`.
No new branch, no Lean/Lake compilation, and no CI/Actions job.
This iteration publishes **source-level proof candidates only**; no new
kernel receipt or axiom audit was generated.

## Pinned existing evidence

The square complex-torus original C2 operator, eigenvalues
`4*pi^2*(m^2+n^2)`, unique zero mode, heat/Mellin regularization and
Dirichlet-series identification on Re(s)>1 have historical accepted
proof receipts in the branch. A separate historical square-zeta
derivative check is archived at
`docs/Jorgenson/inactive-checkpoints-20261012/square-derivative/accepted03`.
Its checked bytes must not be treated as certification of newer files.

## Concrete new source producers

- `ForwardKroneckerRowContinuity.lean`: for each original positive
  real row `f_{m,s}(x)=(m^2+x^2)^(-s)`, uses the actual summable
  `f_{m,3/4}` for inner sum and integral dominated convergence at
  s=1, and the already derived `m^(-3/2)` bound for the outer
  row-series limit (Tannery). The output is continuity of the
  constructed `actualSquareKroneckerRemainder` at one.
- `ForwardKroneckerRealComplexRowComparison.lean`: uses
  `Complex.ofReal_tsum` to identify the actual real row at s=1
  with the separate cotangent/Mittag-Leffler complex row. The
  true continuum integral `pi/m` is included, not assumed.
- `ForwardKroneckerActualRemainderEta.lean`: matches each real
  row's exponential nome to `squareEtaNome`, then identifies the
  full renormalized row sum with the actual `ModularForm.eta(i)`
  q-product.
- `ForwardKroneckerZetaPoleGamma.lean`: uses the genuine Mathlib
  Riemann zeta regular value at one and the actual derivative of
  the Gamma quotient `rowGammaFactor` to determine the pole
  subtraction constant, including `-2*pi*log 2`.
- `ForwardKroneckerRowExpressionFinitePart.lean`: combines the
  independent zeta/Gamma and row/eta calculations into the limit
  of an explicitly defined analytic row expression.
- `ForwardKroneckerGeneralContinuumScaling.lean`: constructs the
  genuine continuum integral at arbitrary m>0 and p>1/2 by
  coordinate scaling from the previously constructed Gamma-Gaussian
  m=1 row; it also identifies the result with `rowGammaFactor/2`.

None introduces `sorry`, a new `axiom`, a free-value metric record,
or a theorem assuming the desired Kronecker constant. Their tactic
proofs still need future authorized Lean kernel checking before
being accepted.

## Exact mathematical normalization

For m>=1, real s>1/2, set

    f_(m,s)(x)=(m^2+x^2)^(-s)
    C(s)=sqrt(pi)*Gamma(s-1/2)/Gamma(s)
    R_m(s)=sum_(n in Z) f_(m,s)(n)-C(s)*m^(1-2s)
    R(s)=2*sum_(m>=1) R_m(s).

The new original-kernel scaling theorem supplies precisely this equality
between the sum-minus-INTEGRAL source definition and the displayed
Gamma-normalized R_m(s). The one-dimensional
integral test gives, for s>=3/4,

    |R_m(s)| <= m^(-2s) <= m^(-3/2),

and Tannery plus dominated convergence establishes continuity
of R(s) as s -> 1 from above. The cotangent-row/Lambert/eta
evaluation gives

    R_m(1)=2*pi*exp(-2*pi*m)/[m*(1-exp(-2*pi*m))]
    R(1)=4*pi*sum_(m>=1) exp(-2*pi*m)/[m*(1-exp(-2*pi*m))]
        =-4*pi*log|eta(i)|-pi^2/3.

The genuine continuum Gamma factor satisfies

    G(s)=2*C(s)
    G(1)=2*pi
    G'(1)=-4*pi*log 2,

and the genuine Riemann zeta has

    zeta_R(t)-1/(t-1) -> EulerGamma  as t->1.

Consequently

    G(s)*zeta_R(2s-1)-pi/(s-1)
      -> 2*pi*EulerGamma -2*pi*log 2.

Using `zeta_R(2)=pi^2/6`, the fully constructed row expression

    B(s)=2*zeta_R(2s)+G(s)*zeta_R(2s-1)+R(s)

has the finite part

    FP_(s=1) B(s)
      = 2*pi*EulerGamma -2*pi*log 2
        -4*pi*log|eta(i)|.

**This is not yet an original square-Epstein finite-part theorem.**
The mathematical identification to prove next is

    E_square(s)=sum_((m,n) in Z^2, (m,n) != (0,0))
                     (m^2+n^2)^(-s) = B(s),   s>1.

It requires the actual zero-mode-excluded double-lattice
reindexing and justified interchange of absolutely convergent
row sums; the row integral is now produced for general m,s.
The remaining lattice comparison must use the original spectral
control/Dirichlet producer, not define `E_square` to be `B`. Once that genuine
identity is proved, the analytic continuation and normalization
are already available from the checked original complex-torus
Mellin producer; the corrected Kronecker/eta value will follow.

## Derived determinant target, not yet a proved endpoint

The completed Mellin function of the CHECKED square spectrum uses
`Lambda(s)=pi^(-s)*Gamma(s)*E_square(s)`, and its constructed entire
regular part `F` satisfies `Lambda=F-1/s-1/(1-s)`.
Identifying `E_square=B` will force

    F(1)-1=EulerGamma-log(4*pi)-4*log|eta(i)|
    Z_square'(0)=-4*log|eta(i)|
    det'(Delta_square)=|eta(i)|^4.

The factor `(4*pi)^(-s)` in the constructed Mellin zeta is correct
because the theta Mellin transform already has `pi^(-s)`;
the ORIGINAL eigenvalue scaling is `(4*pi^2)^(-s)`.
The raw Euclidean and unit-area metric conventions must remain
distinct off the square locus.

An independent high-precision real numerical sanity check gives

    eta(i)                ~ 0.768225422326056659...
    R(1)                  ~ 0.02353282170679760589617...
    FP(E_square) predicted ~ 2.584981759579253217...
    F(1)-1 predicted      ~ -0.89912030107208600175...

The numerical check is neither Lean compilation nor proof.

## Other original-object frontiers (unchanged)

The genuine genus-two compactification has an affine/infinity
overlap, differential coefficients and local node transversality,
but not yet the proper analytic family with an integral
symplectic marking, Fay-normalized period matrix and transported
spin characteristic. Thus the checked theta degeneration is not
yet attached to the original family.

The actual Quillen and Faltings determinant-line identification,
local index curvature, original Green/residue insertion,
Serre-duality factors and one-fibre `2*pi` normalization are
still open. Lattice invariance of the genus-one theta metric
does not supply those canonical global comparisons.
