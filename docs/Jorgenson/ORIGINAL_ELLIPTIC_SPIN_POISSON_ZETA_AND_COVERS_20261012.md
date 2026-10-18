# Jorgenson original elliptic spin spectral iteration — Poisson, zeta, index-two covers

Date: 2026-10-12.
Branch: existing jorgenson/branch.
No new branch, Lean/Lake compilation, CI/Actions job or kernel audit.
All new files named here are UNCOMPILED SOURCE-LEVEL CANDIDATES.

## New mathematical producer chain

1. ForwardSpinShiftedGaussianPoisson.lean:
   derives the shifted AND modulated real-parameter Gaussian Poisson
   identity from Mathlib's genuine Complex.tsum_exp_neg_quadratic.

2. ForwardSpinEllipticDualGaussian.lean:
   derives the true original metric dual quadratic, a strictly positive
   coercivity constant, and a quantitative exponential nonzero-mode
   tail (not a free error field).

3. ForwardSpinEllipticPoissonAlgebra.lean:
   computes the exact two Gaussian time parameters A=4*pi*t/b²
   and B=4*pi*t, the dual Gram quadratic, Z/2 Floquet character,
   and the area Jacobian b/(4*pi*t).

4. ForwardSpinEllipticPoissonFubini.lean:
   defines the literal original, mixed and transformed kernels and
   derives absolute product Gaussian majorants for BOTH infinite
   series rearrangements.

5. ForwardSpinEllipticTwoStagePoisson.lean:
   source-level theorem applying the REAL original shifted spin
   Fourier eigenvalues, two genuine Poisson transformations and
   independent absolute Fubini controls to obtain the exact
   original heat theta functional equation.

6. ForwardSpinEllipticHeatTwoTerm.lean:
   derives the leading H(t)=b/(4*pi*t)+O(t) for ALL half-spin
   characters, with zero t^0 coefficient and a concrete finite
   O(t) error constant.

7. ForwardSpinEllipticSpectralControl.lean:
   constructs the actual SpectralControl and TwoTermExpansion
   producers. Nontrivial spin characters have no zero eigenvalues,
   and their positive spectral index is the full Z² frequency set.

8. ForwardSpinEllipticZetaZero.lean:
   constructs the heat-Mellin regularization of the true
   nontrivial spin spectral zeta, obtaining Z(0)=0 and
   Z'(0)=M_R(0)-b/(4*pi). These endpoints are restricted
   explicitly to epsilon=true OR delta=true.

9. ForwardSpinEllipticZetaDirichlet.lean:
   evaluates the actual cutoff-power Mellin contribution using
   Mathlib.hasMellin_cpow_Ioc at exponent -1 and identifies
   the constructed zeta with the true positive Fourier Dirichlet
   series on Re(s)>1. Thus the continuation is not just
   an invented holomorphic function.

10. ForwardSpinEllipticIndexTwoCovers.lean:
    identifies the three nontrivial half-spin spectra as the odd
    Fourier sectors of three genuine index-two sublattices,
    giving a separate SHORT route to their determinant constants.

These sources reuse the existing checked Fourier differentiation,
holonomy, coercivity, shifted Gaussian summability and generic
Mellin infrastructure without duplicating them.

## Exact arbitrary-tau spin heat identity

Let tau=a+i*b with b>0, and epsilon,delta in {0,1}.
Define actual eigenvalues of the original flat differential expression

  lambda_(m,n;eps,del)
     = 4*pi²/b² *
         [ (n+delta/2-a*(m+epsilon/2))²
             + b²*(m+epsilon/2)² ].

The new two-stage original Poisson source targets exactly:

  H_(eps,del)(t)
     = sum_(m,n in Z) exp(-t*lambda_(m,n;eps,del))
     = b/(4*pi*t) *
         sum_(k,l in Z)
           (-1)^(epsilon*k+delta*l)
           exp(-[(k+a*l)²+b²*l²]/(4*t)).

**Exact metric and phase origin:**
- First Poisson summation over n has A=4*pi*t/b².
- Second Poisson over m has B=4*pi*t, modulation v=-a*l.
- The resulting dual Gram quadratic is
    Q_dual(k,l)=(k+a*l)²+b²*l².
- The character is the original half-spin holonomy
    (-1)^(epsilon*k+delta*l).
- The prefactors multiply to b/(4*pi*t), precisely the
  Euclidean torus area over the scalar 4*pi heat coefficient.

The independent double-sum numerical check (before publication)
showed agreement to floating-point precision for
  (a,b,t)=(0.31,1.2,0.3), (0.8,0.7,0.18), (0,1,0.5)
and all 4 half-characteristics.

## True small-time estimate and zeta normalization

Let

  c(a,b)=b²/(2*b²+1+2*a²)>0,
  C(a,b)=[2/(1-exp(-c(a,b)/8))]².

The original dual Gram quadratic satisfies Q_dual(k,l)
>=c(a,b)*(k²+l²). For (k,l)≠(0,0) and 0<t<=1,

  sum' exp(-Q_dual/(4*t))
     <= C(a,b)*exp(-c(a,b)/(8*t))
     <= 128*C(a,b)*t²/c(a,b)².

Consequently every spin heat trace has the genuine two-term
expansion

  |H_(eps,del)(t) - b/(4*pi*t)|
     <= [32*b*C(a,b)/(pi*c(a,b)²)]*t.

This yields leading=b/(4*pi), constantTerm=0, exponent=1.
In all THREE nontrivial spin sectors, the independent original
half-shift spectral gap excludes the harmonic zero mode and
provides exponential large-time decay. Hence the true twisted
spectral continuation, normalized by the original eigenvalues, has

  Z_spin(s)
    = [s/Gamma(s+1)] *
        [M_R(s) + b/(4*pi)/(s-1)],

where M_R is the Mellin transform of the ORIGINAL heat remainder
H(t)-1_(0,1]*(t)*b/(4*pi*t), and

  Z_spin(0)=0,
  Z_spin'(0)=M_R(0)-b/(4*pi).

The actual positive Dirichlet agreement for Re(s)>1 is a new
source-level endpoint; its source still needs kernel checking when
permitted.

## Index-two covering reduction for the missing determinant constant

Rather than reprove the second Kronecker limit for each character,
use genuine 2-to-1 torus coverings. Their Fourier frequency
decompositions are proved termwise in the new source.

Original periods: (1,tau), area b.

- epsilon=1, delta=0:
    cover basis (2,tau), modulus tau/2.
    cover dual modes (r/2,n).
    even r -> scalar; odd r -> (1/2,0) spin.

- epsilon=0, delta=1:
    cover basis (1,2*tau), modulus 2*tau.
    cover dual modes (m,r/2).
    even r -> scalar; odd r -> (0,1/2) spin.

- epsilon=1, delta=1:
    cover basis (2,1+tau), modulus (1+tau)/2.
    cover dual modes (r/2,n-r/2).
    even r, n=m+n_original -> scalar;
    odd r, n=m+n_original+1 -> (1/2,1/2) spin.

Thus the EXPECTED exact spectral equality on Re(s)>1 is

   Z_cover(s)=Z_scalar(s)+Z_spin(s),

with the SAME excluded scalar zero mode on both sides.
The zeta derivatives then give

   det Delta_spin = det' Delta_cover / det' Delta_scalar.

The infinite-series parity reindex and geometric closed-operator
identification of the cover spectra remain separate source producers:
the committed covering file proves their ORIGINAL MODE-BY-MODE
identifications, not yet the global zeta direct-sum statement.

For the original raw Euclidean scalar convention, the independent
general elliptic Kronecker formula is

   det' Delta_(1,tau)=b²*|eta(tau)|^4.

Under a common Euclidean rescaling omega1, the nonzero scalar
determinant scales by |omega1|², not |omega1|^4, since
Z_scalar(0)=-1. Accordingly the index-two-cover reduction would give

  det Delta_(1/2,0)
       = |eta(tau/2)/eta(tau)|^4,
  det Delta_(0,1/2)
       = 4*|eta(2*tau)/eta(tau)|^4,
  det Delta_(1/2,1/2)
       = |eta((tau+1)/2)/eta(tau)|^4.

These are normalization targets, NOT new Lean-certified results:
the general-tau scalar determinant and the cover spectral
direct-sum theorem are still open upstream.

Independent high-precision checks at tau=i,
tau=0.3+1.2*i and tau=0.1+0.7*i agree with the corresponding
|theta4/eta|², |theta2/eta|², |theta3/eta|² identities, respectively.

## Remaining original-object gaps, prioritized

1. Finish the original arbitrary-tau UNTWISTED first Kronecker
   determinant with exact raw-vs-unit-area scaling, reusing
   existing new general-tau cotangent row and area-one dual
   lattice producer. Then close the index-two cover zeta
   direct-sum parity reindex and twisted eta constants.
2. On the actual elliptic spin line, construct the global
   L2 Hilbert space, complete equivariant Fourier basis and
   closed twisted Dolbeault/Dirac graph. Current modes,
   heat and zeta are derived for the original differentiated
   Fourier expression, not yet the fully closed geometric
   spin operator.
3. On the actual compact nonseparating genus-two family,
   construct proper smooth analytic gluing, continuous
   integral symplectic marking, normalized periods and
   transported theta characteristic, then attach the
   existing finite-theta estimates and Fay finite shift.
4. Prove genuine plumbed scalar AND spin determinant
   asymptotics with the same zero-mode and local-index
   normalization; the elliptic flat calculation alone is
   insufficient for Jorgenson Theorems 3.11/3.12.
5. Complete the original determinant/theta line identification,
   Quillen local-index curvature, Faltings Green/residue and
   Serre-duality metric comparison in one actual frame.
6. Close the round-sphere (genus zero) zeta special derivative
   and the elliptic a(1)=0 normalization before applying the
   genus recurrence and final DRR isometry.

## Verification limits

New producer imports were statically inspected, and missing
project-local imports were not found. The source contains no
explicit sorry, admit or new axiom declarations.
Several proof tactics remain UNCOMPILED, as explicitly requested;
there is no claim of Lean acceptance or no elaboration errors.

Static corrections in this iteration included:
- the Fubini mixed-kernel complex cast parenthesis;
- direction of the true complex exponential integer multiplication;
- final two-dimensional dual-index Fubini ordering;
- a dotted Mathlib import;
- restriction of twisted Z(0)=0 to nontrivial characters,
  preserving the genuine trivial harmonic mode.

No new branch or CI/Lean compilation was performed.
