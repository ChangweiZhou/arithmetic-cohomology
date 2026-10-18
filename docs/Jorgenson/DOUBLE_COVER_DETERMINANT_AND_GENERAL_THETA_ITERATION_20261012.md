# Jorgenson: original spin cover determinant and general-tau scalar theta

Date: 2026-10-12. Existing branch: jorgenson/branch.
No Lean/Lake compilation, CI/Actions run, or new branch.

These are genuine mathematical producer CANDIDATES committed as Lean source.
They have not been elaborated or kernel certified. Existing checked
spectral/Mellin producers are not modified or falsely re-certified.

## 1. New original-geometry spectral bridge (no free comparison field)

New modules:

- ForwardSpinIntegerParitySummation.lean:
  explicit Z ≃ Z ⊕ Z including all negative integers and
  two-sided summable even/odd series decomposition.
- ForwardSpinCoverParityIndex.lean:
  full Z² parity equivalences for each actual index-two cover,
  including diagonal shear (r,n)=(2m,m+n) and
  (2m+1,m+n+1).
- ForwardSpinCoverHeatDirectSum.lean:
  actual Fourier covering heat sums from the earlier
  original eigenvalues and genuine equality
  H_cover(t)=H_scalar(t)+H_spin(t), for t>0.
- ForwardSpinCoverSpectralControl.lean:
  full covering heat summability, exactly one harmonic scalar
  zero mode, two times the original b/(4*pi*t) leading
  coefficient and ZERO heat t^0 term; constructs
  SpectralControl and TwoTermExpansion from actual sources.
- ForwardSpinCoverMellinDirectSum.lean:
  independently defined original scalar and cover zeta
  regularizations from their OWN literal heat remainders,
  with the correct distinct mode counts 1,1,0.
  The original covering heat identity gives
  M_cover(s)=M_scalar(s)+M_spin(s), Re(s)>-1,
  and then Z_cover(s)=Z_scalar(s)+Z_spin(s).
- ForwardSpinCoverDeterminantRatio.lean:
  derives the local-neighborhood derivative identity
  Z'_cover(0)=Z'_scalar(0)+Z'_spin(0) and the ACTUAL
  exponential determinant product and quotient, without
  eta or arbitrary Quillen metric hypotheses.

The decisive original-object endpoint is now the source-level
candidate

  det'_cover = det'_base_scalar * det_nontrivial_spin,

  det_nontrivial_spin = det'_cover / det'_base_scalar.

All terms on both sides are DEFINED by their independent actual
heat-Mellin zeta derivatives; none is simply set equal to the
desired ratio.

Cover modes by period basis:
  x   : (2,tau)       -> (r/2,n)        -> spin (1/2,0)
  y   : (1,2*tau)     -> (m,r/2)        -> spin (0,1/2)
  diag: (2,1+tau)     -> (r/2,n-r/2)    -> spin (1/2,1/2)

The scalar harmonic zero mode is present once on each cover AND
once on the base. The three nontrivial spin sectors have none.
This produces Z_cover(0)=Z_scalar(0)=-1, Z_spin(0)=0;
it avoids an otherwise erroneous factor from 2-to-1 covering
degree or zero-mode counting.

## 2. General-tau scalar theta functional equation is now derived

New modules:

- ForwardEllipticAreaOneThetaPoisson.lean:
  constructs the ORIGINAL area-one literal Epstein theta

  Theta_(a,b)(s)=Σ_(m,n∈Z²)
    exp[-pi*s*((n-a*m)^2+b^2*m^2)/b],  b>0.

  It explicitly equals the original untwisted Fourier heat
  H_scalar(b*s/(4*pi)). Specialize the independently
  constructed TWO-stage arbitrary-tau spin Poisson summation
  to the trivial half-character, then reindex the dual lattice
  by the true quarter rotation (k,l)->(l,-k). This derives

  Theta_(a,b)(s)=s^(-1)*Theta_(a,b)(1/s), s>0.

  No 'assume theta FE' record or square-lattice factorization is used.

- ForwardEllipticAreaOneThetaMellin.lean:
  derives positive-time continuity from the original
  spectral heat function, real positive spectral gap,
  exponential long-time decay of Theta-1, and rapid
  decay vs all real powers. The existing Mathlib WeakFEPair
  is populated from these ACTUAL mathematical proofs with
  k=1, epsilon=1, f0=g0=1, giving constructed completed
  theta Mellin regular parts and the actual Mellin identity
  on Re(s)>1.

This fills a major missing precondition for the ORIGINAL
arbitrary-tau scalar determinant. It is not yet its eta value.

## 3. Exact scalar/cover eta normalization that remains to attach

Let tau=a+i*b, b>0. The original raw scalar Laplacian
has eigenvalues

   lambda_(m,n)=4*pi^2/b^2 *((n-a*m)^2+b^2*m^2).

The expected genuine first Kronecker limit for the literal
UNNORMALIZED Epstein series
E_tau(s)=Σ'_(m,n) ((n-a*m)^2+b^2*m^2)^(-s) is

  E_tau(s) - [pi/b]/(s-1)
    -> [2*pi/b]*(gamma-log(2*b)-2*log|eta(tau)|).

To obtain it from actual original shifted rows:
  E_tau(s)=2*zeta_R(2s)
    +[2*sqrt(pi)*Gamma(s-1/2)/Gamma(s)]
          *b^(1-2s)*zeta_R(2s-1)
    +2*Σ_(m>=1) R_m(s).

Here R_m(s) is a TRUE shifted integer row minus its own
complete continuum integral. The existing new original
cotangent-row and conjugated nonreal eta-nome producer gives

  R_m(1)=2*pi/(m*b)*Re(q^m/(1-q^m)),
  q=exp(2*pi*i*tau).

The actual Mathlib Dedekind eta product should then give

  Σ_(m>=1) Re[q^m/(m*(1-q^m))]
      = -log|eta(tau)| - pi*b/12.

Consequently the eta Lambert contribution cancels the
zero-row 2*zeta_R(2)=pi^2/3 exactly, preserving the
normalization shown above.

**The outstanding quantitative analytic producer** is a
shift-UNIFORM bound and continuity at s=1 of R_m(s).
The unshifted square monotone integral test does not
apply directly to a moving center a*m. A suitable honest
substitute is the bounded-variation sum/integral inequality

  |Σ_(n∈Z) f(n+u)-∫_R f(x)dx|
       <= TotalVariation(f)
       =2*(m*b)^(-2s)

for f(x)=[x^2+(m*b)^2]^(-s), s>1/2.
Uniform in ALL real shifts u (hence in a*m), this yields
a summable m^(-3/2) envelope for s∈[3/4,5/4],
with a b-dependent finite constant. Prove it from the
literal unimodal reciprocal-quadratic kernel and
integral comparisons rather than assuming uniformity.

Then attach the actual general-tau Mellin/FE function to
the Epstein series and evaluate the eta determinant:

  det' Delta_raw(1,tau)=b^2*|eta(tau)|^4.

For an actual raw Euclidean elliptic torus with first
primitive period omega1 and ratio tau, the determinant is

  det' Delta_raw(omega1,omega1*tau)
     =|omega1|^2*b^2*|eta(tau)|^4,

since the scalar zeta zero is -1. Apply this to the
three explicit covering bases to obtain the targets

  det_spin(1/2,0)
     =|eta(tau/2)/eta(tau)|^4,
  det_spin(0,1/2)
     =4*|eta(2*tau)/eta(tau)|^4,
  det_spin(1/2,1/2)
     =|eta((tau+1)/2)/eta(tau)|^4.

These explicit eta values remain SOURCE-UNPROVED. The
ACTUAL determinant ratio from the separately constructed
heat/Mellin zetas is now authored.

## 4. Numerical normalization control (not Lean proof)

Independent high-precision mpmath tests for
tau=i*0.7, tau=0.31+1.2i and tau=0.73+0.6i gave
area-one reciprocal-theta residuals around 10^-18
(finite lattice truncation). All three eta covering
ratio formulas matched their scalar-cover metric
normalizations within floating point/truncation error.

## 5. Further independent paper-level gaps

- Geometric identification of character-equivariant L2
  completion and closed Dolbeault/Dirac spin graph with
  the original Floquet spectrum. Current spin heat and
  determinant sources use the differentiated Fourier
  expression and its derived coefficients.
- Proper compact nonseparating genus-two family, integral
  symplectic marking, genuine nonzero-t A/B periods,
  correctly normalized Fay finite shift and actual
  transported spin theta characteristic.
- Matched scalar and spin plumbing spectral determinant
  asymptotics (collar parametrix, low eigenvalues,
  heat-trace control and zero-mode conventions).
- Genuine spherical genus-zero continued scalar/spin zeta
  derivative, not merely multiplicity/real convergence.
- Canonical determinant/theta-line identification and the
  Quillen/Faltings Green/residue/Serre metric comparison in
  one original frame, including exact 2*pi scaling.
- Theorem 3.13 genus recurrence and elliptic a(1)=0
  remain consumers of the foregoing genuine producers.

No compilation or new branch was performed. All modules
are proof candidates, not silently promoted into the checked
square-torus historical acceptance chain.

## 6. Additional source-level attachment: authentic scalar/cover Dirichlet spectra

A further module was committed after the initial report:

  ForwardSpinCoverOriginalDirichlet.lean

It proves the actual Mellin-to-Dirichlet bridge at Re(s)>1 using
Mathlib's genuine cutoff-power and constant Mellin integrals,
the already existing positive heat-mellin spectral theorem,
and the true scalar/cover zero-mode count. In particular

  Z_scalar(s) = sum_(lambda_scalar>0) lambda_scalar^(-s),
  Z_cover(s) = sum_(lambda_cover>0) lambda_cover^(-s),

with exactly the original independently constructed positive
Fourier eigenvalues. The proof is a genuine analytic transfer
lemma applied to CONSTRUCTED SpectralControl and
TwoTermExpansion producers, rather than a new free
'original zeta agrees with spectral series' structure field.

Combining it with the prior cover Mellin and determinant modules,
the index-two determinant ratio is connected, source-level,
to the actual scalar and half-spin spectral Dirichlet functions.
The arbitrary-tau scalar eta VALUE remains the next mathematical
frontier; these files are all still uncompiled source candidates.

