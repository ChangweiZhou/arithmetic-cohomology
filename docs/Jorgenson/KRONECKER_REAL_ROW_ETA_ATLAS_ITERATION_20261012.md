# Jorgenson: Kronecker real rows, actual eta(i), and the genus-two atlas

Date: 2026-10-12. Work committed directly to the existing jorgenson/branch.
NO Lean/Lake compilation, hosted CI, new branch, or kernel audit was run.

All newly written Lean sources in this iteration are SOURCE-LEVEL CANDIDATES,
not kernel-checked theorems. The existing checked square-operator spectral
Dirichlet identification and its historical receipt remain undisturbed.

## Spectral arithmetic: the genuine row remainder

New sources:

- RequestProject/Jorgenson/ForwardKroneckerActualRowDomination.lean
- RequestProject/Jorgenson/ForwardKroneckerRowSeriesDomination.lean
- RequestProject/Jorgenson/ForwardKroneckerActualRowAtOne.lean

For real m>=1 and s>1/2, let

    f_(m,s)(x) = (m^2+x^2)^(-s),
    R_m(s) = f_(m,s)(0) + 2 sum_(n>=1) f_(m,s)(n)
                            - integral_R f_(m,s)(x) dx.

From the actual integrability/Gamma-Gaussian estimates and monotone
sum-integral comparison, the source develops

    |R_m(s)| <= m^(-2s).

For every real s>=3/4, this implies the UNIFORM summable majorant

    |R_m(s)| <= m^(-3/2).

Thus the actual renormalized series sum_(m>=1) R_m(s) converges absolutely
for s>=3/4. No summability premise for the original row is postulated.

The s=1 full continuum integral is also normalized by actual scaling
and Mathlib's Gamma(1/2)=sqrt(pi) identity:

    integral_R dx/(m^2+x^2) = pi/m
    2*integral_(0,infty) dx/(m^2+x^2) = pi/m.

The remaining checked bridge at s=1 is the equality with the earlier
cotangent row, whose exact value is

    R_m(1) = 2*pi*exp(-2*pi*m)/[m*(1-exp(-2*pi*m))].

Uniform row domination does NOT by itself prove pointwise continuity in s.
That requires the actual integral and tsum dominated-convergence theorems.

## Original modular eta product

New sources:

- RequestProject/Jorgenson/ForwardKroneckerLambertLogProduct.lean
- RequestProject/Jorgenson/ForwardSquareEtaLambertBridge.lean

For 0<q<1 the real logarithmic power series of Mathlib, plus a
genuinely summable product-geometric double-series majorant, yields

    sum_(k>=1) q^k/[k*(1-q^k)] = -sum_(n>=1) log(1-q^n).

The second file applies that identity to the literal Mathlib modular
Dedekind eta function at tau=i, where q=exp(-2*pi), and obtains

    log |eta(i)| = -pi/12 - sum_(k>=1) q^k/[k*(1-q^k)].

No free eta constant is used. This pins the qParam 24 normalization.
The square determinant is predicted to satisfy

    Z'_sq(0) = -4 log|eta(i)|,
    det'(Delta_sq) = |eta(i)|^4,

for eigenvalues 4*pi^2*(m^2+n^2) excluding exactly one zero mode.
These last determinant identities remain OPEN until the genuine
Epstein/Mellin finite part is identified with the row decomposition.

## Explicit compact-family geometric atlas

New source:

- RequestProject/Jorgenson/ForwardHyperellipticChartOverlapEquiv.lean

The module constructs a mutual inverse between the nonzero-coordinate
loci of the two literal curve charts:

    y^2=(x^2-t)(1-x^2)(4-x^2)
    w^2=(1-t*u^2)(u^2-1)(4*u^2-1)

with transition (u,w)=(1/x,y/x^3), inverse (x,y)=(1/u,w/u^3).
The overlap preserves the actual defining equations in both directions.
This is a direct solution-set equivalence, NOT an assumed family structure.

The existing ForwardHyperellipticAffineJacobian source is extended with

    F(t,x,y) = F(0,x,y) + t*(1-x^2)*(4-x^2).

The coefficient of t at the central node is +4; the corresponding
uncorrected tangent-coordinate smoothing coefficient is -4t.
The fully normalized Fay plumbing parameter is NOT identified with t
or -4t without analytic coordinate correction.

Remaining original geometry: proper analytic gluing, A/B integral homology
marking, globally A-normalized periods, asymptotics, and spin-characteristic
transport. The checked theta estimates do not replace these tasks.

## Precise next cuts

1. Original full Epstein sum splitting for Re(s)>1:
   E(s)=2*zeta_R(2s)+2*C(s)*zeta_R(2s-1)+2*sum_m R_m(s),
   C(s)=sqrt(pi)*Gamma(s-1/2)/Gamma(s).
2. Pointwise continuity of R_m(s) at s=1 and the uniform limit of the
   row series using the established m^(-3/2) majorant.
3. Laurent constant from the actual Riemann-zeta pole and Gamma derivative;
   then use the actual eta bridge to finish the square Kronecker value.
4. Construct compact marked geometry and the actual period/characteristic
   transport, not a record whose fields assume Fay's limit.
5. Canonical Quillen/Faltings: determinant/theta line identification,
   curvature, original Green/residue insertion, Serre-duality and 2*pi
   normalization. The genus-one theta-metric lattice descent is already
   present but is NOT the Quillen comparison.

## Numerical cross-check only (not a Lean proof)

    Lambert(q)                         = 0.00187268244976854611564...
    |eta(i)|                           = 0.768225422326056659003...
    F(1)-1 predicted                  = -0.899120301072086001755...
    Z'_sq(0) predicted                = 1.054688280995671930617...
    det'(Delta_sq) predicted          = 0.348300982421419214796...

Existing verification receipts apply solely to their recorded older
source hashes. No new proof check is claimed here.
