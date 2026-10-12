# Jorgenson: three substantive original-object gap discharges

Date: 2026-10-12. Existing branch: jorgenson/branch.
No Lean compilation, CI/Actions, or new branch was used.
The Lean producers named here are uncompiled source drafts. This report
also gives complete ordinary mathematical derivations (apart from
explicitly identified analytic/topological steps) rather than treating
theorems as desired-value fields.

## 1. Arbitrary elliptic modulus: original scalar first Kronecker limit

Let tau=a+i b with a real and b>0. The ACTUAL closed geometric
Euclidean-torus scalar Fourier eigenvalues from the original
FlatTorus modes are

  lambda_(m,n) = 4*pi^2/b^2 * [ (n-a*m)^2 + b^2*m^2 ].

The sole zero eigenvalue occurs at (m,n)=(0,0). Define the genuine
(unscaled) Epstein series for real s>1 by

  E_tau(s) =
    sum_((m,n) in Z^2\{(0,0)})
        [(n-a*m)^2+(b*m)^2]^(-s).

Source ForwardEllipticOriginalSpectrumQuadratic identifies this
quadratic with |m*tau-n|^2 from the actual period coordinate
and proves the unit-area eigenvalue factor b.

### 1.1 The genuine shifted row is NOT a doubled positive series

For any horizontal shift u and vertical v>0, partial fractions and
the genuine cotangent Mittag-Leffler identity give

  sum_(n in Z) 1/[(n+u)^2+v^2]
    = (pi/(2*i*v)) *
        [cot(pi*(u-i*v)) - cot(pi*(u+i*v))].

Take q=exp(2*pi*i*(u+i*v)). Mathlib's genuine cotangent exponential
representation and complex conjugation then give

  sum_(n in Z) 1/[(n+u)^2+v^2]
    = pi/v * (1+2 Re(q/(1-q))).

This is now represented by two new uncompiled modules
  ForwardEllipticShiftedCotangentRow.lean,
  ForwardEllipticCotangentNome.lean.

To match the ACTUAL m-th torus Fourier row, use u=-ma, v=mb for
positive integer m. The corresponding nome is the CONJUGATE of
q_tau^m where q_tau=exp(2*pi*i*tau); its real part agrees.
Thus the true (not symmetrized by hand) row-minus-continuum value
at s=1 is

  R_m(1) = (2*pi/(m*b)) Re[q_tau^m/(1-q_tau^m)].

This is the central missing general-tau arithmetic computation.
The a=0 construction was insufficient because shifted ±n modes
are no longer individually equal.

### 1.2 Full Epstein Laurent coefficient, including b

For s>1, let

  C(s) = sqrt(pi)*Gamma(s-1/2)/Gamma(s),
  R_m(s)=sum_(n in Z)[(n-m*a)^2+(m*b)^2]^(-s)
           - C(s)*(m*b)^(1-2s).

The elementary monotone integral test applies to
f(x)=(x^2+(mb)^2)^(-s). For a real shift r in [0,1],
split the integers into f(n+r), f(n+1-r), n>=0.
Each shifted nonnegative half differs from the integral on [0,infty)
by at most f(0). Consequently

  |R_m(s)| <= 2*(m*b)^(-2s).

For any fixed b>0, s in [3/4,5/4], this is bounded by
a finite b-dependent constant times m^(-3/2).
Thus sum_(m>=1) R_m(s) is absolutely and uniformly convergent
near s=1; individual row sums and continuum integrals are continuous
by dominated convergence. This justifies s->1 termwise.

The actual m=0 integer line gives 2*zeta_R(2s). Pair the two
m-signs (with a changed n-index); the original lattice Fubini
and Gamma integration give, with no missing factors,

  E_tau(s) =
    2*zeta_R(2s)
    +2*C(s)*b^(1-2s)*zeta_R(2s-1)
    +2*sum_(m>=1) R_m(s).

Mathlib provides the actual
  C(1)=pi, C'(1)=-2*pi*log 2,
  zeta_R(t)-1/(t-1)->EulerGamma,
  2*zeta_R(2)=pi^2/3.

The continuum pole term is

  2*C(s)*b^(1-2s)*zeta_R(2s-1)
    = pi/[b*(s-1)]
      + (2*pi/b)*(EulerGamma-log(2*b)) + o(1).

For q=q_tau the absolutely convergent complex Taylor-log and
Lambert double series, with |q|<1, establish

  sum_(m>=1) q^m/[m*(1-q^m)]
    = -sum_(n>=1) Log(1-q^n).

Every 1-q^n lies in the open right half-plane; the principal Log
therefore has real part log|1-q^n|. The TRUE eta product gives

  log|eta(tau)| = -pi*b/12 + sum_(n>=1) log|1-q^n|.

Therefore

  2*sum_(m>=1)R_m(1)
     = (4*pi/b) Re sum_(m>=1) q^m/[m*(1-q^m)]
     = -(4*pi/b)*log|eta(tau)| - pi^2/3.

The pi^2/3 from the zero-m row CANCELS the -pi^2/3 from the
eta product. Hence the complete FIRST KRONECKER LIMIT for the
original general-period scalar Epstein function is

  E_tau(s) = pi/[b*(s-1)]
     + (2*pi/b)*(EulerGamma-log(2*b)
                    -2*log|eta(tau)|) + o(1).

This is a mathematical derivation, not a kernel-checked Lean
theorem in the current repo. The sources currently formalize the
original shifted cotangent sum, its nome, the literal original
closed-torus quadratic, and the scalar area-scaling law.
The shifted uniform row-limit and full general tau analytic
continuation still need explicit Lean producers.

### 1.3 Area-one lattice: original Poisson self-duality

Let Lambda=(Z+tau Z)/sqrt(b) as a Euclidean lattice of area 1.
An actual basis and its reciprocal basis are:

  e1=(1/sqrt(b),0), e2=(a/sqrt(b),sqrt(b));
  f1=(sqrt(b),-a/sqrt(b)), f2=(0,1/sqrt(b)).

Then e_i dot f_j=delta_ij, det(e1,e2)=1.
Under J(x,y)=(-y,x),
  J(e1)=f2, J(e2)=-f1.

Therefore the DUAL lattice is literally J(Lambda), and the
index rotation (m,n)->(-n,m) is an integral unimodular isometry.
This establishes the exact geometric self-duality underlying the
two-dimensional Gaussian Poisson formula for EVERY tau, not
just the orthogonal square lattice.

The new source ForwardEllipticAreaOneDualLattice.lean produces
the dual bases, scalar products and norm identities. The full
general 2D Poisson sum/complex Mellin continuation is not yet
attached as a Lean theorem.

Let
  Lambda_tau(s)=pi^(-s)*Gamma(s)*b^s*E_tau(s).
Poisson self-duality implies Lambda_tau(s)=Lambda_tau(1-s)
and residues +1 at s=1 and -1 at s=0 (single omitted zero mode).
Its entire correction has finite value

  F_tau(1)-1
    = EulerGamma-log(4*pi*b)-4*log|eta(tau)|.

Original UNNORMALIZED Euclidean eigenvalues give
  Z_tau(s) = [b/(2*pi)]^(2*s) * E_tau(s)
           = [b/(4*pi)]^s * Lambda_tau(s)/Gamma(s).

This normalization forces Z_tau(0)=-1 and
  Z_tau'(0)=-2*log b-4*log|eta(tau)|.

Thus the genuine general-elliptic SCALAR determinant is

  det' Delta_(Euclidean,tau) = b^2*|eta(tau)|^4.

For area-one metric g_unit=g_Euclidean/b, the eigenvalues
are multiplied by b. The new source
ForwardScalarSpectralAreaNormalization.lean derives
det'(c Delta)=det'(Delta)/c from the actual zeta derivative
and Z(0)=-1. Thus

  det' Delta_(area-one,tau) = b*|eta(tau)|^4.

These are the mathematical elliptic scalar endpoints; the
paper's SPIN / Quillen determinant and normalization must still be
attached to the original twisted bundles, not identified by fiat.

### 1.4 Genuine half-characteristic spectral gap

New source ForwardFlatTorusSpinHalfSpectrum.lean constructs the
twisted original flat-torus eigenfunctions at character holonomies
(-1)^epsilon,(-1)^delta, with epsilon,delta in {0,1}.
Their exact eigenvalues are

  lambda_(m,n;eps,delta)
     = 4*pi^2/b^2 *
       [ (n+delta/2 - a*(m+eps/2))^2
          + b^2*(m+eps/2)^2 ].

If epsilon or delta is 1, each integer plus 1/2 has absolute value
at least 1/2. The previously constructed quadratic coercivity gives

  lambda >= flatTorusCoercivity(a,b)/4 > 0.

Thus all three nontrivial half-characters have NO zero mode.
This establishes the genuine spectral-gap input for the elliptic
spin anchor, not the actual twisted zeta derivative nor the global
spin/Quillen determinant-line comparison.

## 2. Original genus-two Fay normal period: now an EXACT constant

The original nonseparating hyperelliptic family is

  C_t : y^2=(x^2-t)(1-x^2)(4-x^2), 0<t<1/16,

with nodal central elliptic normalization
  E : v^2=(1-x^2)(4-x^2),  P±=(0,±2).

The original A/B cycles and exact holomorphic remainder
I0(t)=-alpha(t)/(4*pi*i)*log t+H(t)
have already been derived mathematically in
docs/Jorgenson/FORWARD_GENUS_TWO_EXPLICIT_FAY_20261011.md,
but the compact homology transport is still not encoded in Lean.

Let g(x)=1/sqrt((1-x^2)(4-x^2)). The universal finite collar term is

  J = integral_0^1 [g(x)-1/2]dx/x
    = 1/2 * integral_0^1
          [1/sqrt((1-u)(4-u))-1/2]du/u,
    u=x^2.

Set A=sqrt(4-u), B=2sqrt(1-u).
Then A^2-B^2=3u and
  u*(A+B)/(A-B)=(A+B)^2/3.

Integrating the regularized collar by the substitution
  r=sqrt((1-u)/(4-u))
and using the above rationalization yields

  J = (1/4)*log(16/3).

The remainder from the central arcosh collar is (1/2)*log 2, so

  H(0)=1/2*log2+J = (1/4)*log(64/3)
      = 0.7650676986728905412770368729566334259514....

This replaces the earlier numerical/fitted finite part with a CLOSED
exact value. Source ForwardHyperellipticCollarFiniteConstant.lean
includes the rationalized identity and endpoint, but full
change-of-variables/integral equality is not yet Lean formalized.

Define the actual complete elliptic integrals

  Kminus=integral_0^(pi/2) dtheta/sqrt(1+3*sin(theta)^2)
        =K(-3),
  Kplus =integral_0^(pi/2) dtheta/sqrt(1-sin(theta)^2/4)
        =K(1/4).

At t=0 the original periods and regular B integral are
  alpha(0)=i*pi,
  beta(0)=-i*pi/2,
  gamma(0)=-2i*Kminus,
  I1(0)=Kplus/2.

The actual A-normalized B-period is
  Omega22(t)=-(2/alpha(t))*
               [I0(t)-(beta(t)/gamma(t))*I1(t)].

Its true constant in
  Omega22(t)=log(t)/(2*pi*i)+C0+O(t)
therefore is

  C0=i*[ log(64/3)/(2*pi) - Kplus/(4*Kminus) ]
    = 0.096206743500897014453011623125... * i.

The normalized period nome q=exp(2*pi*i*Omega22) thus has
  lim_(t->0+) q(t)/t
    =exp(2*pi*i*C0)
    =(3/64)*exp(pi*Kplus/(2*Kminus))
    =0.5463558381901322501314537638555891239119....

Source ForwardHyperellipticFayConstantExact.lean constructs
these ORIGINAL elliptic-K integrals and the explicit A/B
normalization algebra/exponential. It does not manufacture
a free Fay constant. Note three different quantities:

  local-node tangent U*V ≈ -4*t;
  true normalized genus-two q/t ≈0.54635583819;
  2-isogenous elliptic-quotient q_-(t)/t^2≈9/4096.

They must never be equated without a nontrivial coordinate and
polarization comparison.

Remaining actual compact-family work: analytic proper gluing of
the double-cover charts, an integral symplectic A/B marking
through the plumbing, characteristic/spin transport, and the
original period-to-theta comparison. The exact C0 eliminates
a previously uncomputed analytic constant but does not replace
those constructions.

## 3. Original P1 / sphere scalar spectral producer

For the ROUND UNIT sphere (area 4*pi), the true scalar eigenvalues
are l(l+1), with multiplicity 2l+1, l>=0; the zero l=0 mode is
single. Source ForwardSphereScalarSpectralInputs.lean constructs
the literal positive-frequency Dirichlet series

  Z_S2(s)=sum_(l>=1) (2l+1)/[l(l+1)]^s, Re(s)>1,

and derives a p-series summability bound. This is not yet the
Arakelov-scaled P1 spectral normalization.

An analytic continuation and derivative at zero follow without
a free spectral-constant field. Let w=l+1/2 and apply the binomial
expansion for |1/(4w²)|<1:

  Z_S2(s)=2*sum_(j>=0) (s)_j/(j!*4^j) *
                    zeta_H(2s+2j-1,3/2).

For s near zero the j=1 term has Hurwitz zeta's simple pole.
The finite limit gives

  Z_S2(0)=2*zeta_H(-1,3/2)+1/4=-2/3.

Differentiation gives, with psi the digamma function,

  Z_S2'(0)=4*zeta_H'(-1,3/2)
       -psi(3/2)/2
       +2*sum_(j>=2) zeta_H(2j-1,3/2)/(j*4^j).

The convergent remainder can be summed by the elementary
Taylor log and finite cutoff summation:

  2*sum_(j>=2) zeta_H(2j-1,3/2)/(j*4^j)
      =4*zeta_R'(-1)-4*zeta_H'(-1,3/2)
       +1/2-log2-EulerGamma/2.

Using the genuine Hurwitz identities
  psi(3/2)=2-EulerGamma-2log2,
  zeta_H'(-1,3/2)=-zeta_R'(-1)/2-(13/24)log2,

the square-root terms and digamma cancel to give the exact
ROUND-SPHERE scalar endpoints

  Z_S2'(0)=4*zeta_R'(-1)-1/2,
  det' Delta_S2=exp(1/2-4*zeta_R'(-1))
     =3.1953114860591860839... .

This derivation is ordinary spectral analysis, not yet a fully
kernel-checked Hurwitz-zeta producer. Crucially it does NOT
determine Jorgenson's P1 Arakelov/Spin a(0): those require the
true P1 Arakelov metric, spin spectrum, Dolbeault factor and
canonical metric comparison. The conditional
DeligneConstant_Lemma3.A0SpectralData.spectral_a0 is an input
field, not a proof.

## 4. Remaining paper-level producers, not certification issues

The mathematically derived general-τ scalar determinant, exact
genus-two C0 and round-sphere scalar zeta do not close:

1. The genuine nontrivial elliptic half-characteristic determinant
   (and its small-holonomy epsilon->0 asymptotic / theta derivative)
   using the ACTUAL twisted spectrum.
2. Proper compact genus-two family, symplectic integral
   marking and theta characteristic matching, followed by
   scalar AND spin plumbed-family heat/zeta convergence.
3. Jorgenson/Wentworth/Faltings scalar-spin Quillen metric
   comparison on the same determinant-of-cohomology line,
   with Green/residue insertion, Serre duality, zero modes,
   and the exact paper 2*pi normalization.
4. P1 original Arakelov/scalar/spin spectrum and a(0);
   genus recurrence from genuine degeneration.

None of these may be replaced by a conditional structure
stating its own final isometry or eta constant.

## 5. Evidence and future merge boundaries

Source-level Lean producers were committed on the existing branch
with [skip ci], no Lean compilation or new branch. Some exact
partial algebra and geometric facts are represented directly;
the general-τ Mellin/Poisson Laurent derivation, Fay analytic
integral identity and S² Hurwitz analytic continuation are
described mathematically above and remain to be formalized as
original-object Lean theorems. Historical checked square source
receipts remain bound to their exact old source hashes.

No complete Jorgenson paper theorem or DRR metric comparison is
claimed by these results.
