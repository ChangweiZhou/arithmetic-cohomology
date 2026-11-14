# Jorgenson: original-branch proof bisection and analytic producer iteration

Date: 2026-10-12. Branch: `jorgenson/branch` in
`ChangweiZhou/arithmetic-cohomology`. No new branch, Lean compilation,
Lake, test suite or CI was started by this iteration.

## Scope and certification policy

This is a **mathematical/source-level** reverse-dependency bisection.
`ForwardElliptic*.lean` files added in this iteration are **uncompiled
candidates**. No accepted elaboration receipt is claimed for them; a proof
term written in a file is not yet kernel certification. The pre-existing
source-level/checked distinctions in
`BISECTION_GAP_AUDIT_20261012.md` remain in force.

The aim was to remove genuinely missing analytic constructions rather
than add another record with a desired Kronecker or Quillen equality
as a field.

## Reverse bisection: final theorem to first missing producers

1. Jorgenson original canonical Quillen/Deligne/Faltings isometry and
   genus-wide constant require the **same** determinant-line map, its
   actual Quillen and Faltings norms, and the exact genus recurrence.
2. The genus recurrence needs a **genuine nonseparating one-node family**
   with transported spin data and matched scalar/spin determinant
   asymptotics, plus genuine genus-zero and genus-one constants.
3. The original genus-one scalar/spin constants reduce to original
   arbitrary-period scalar eta spectral determinants plus the already
   constructed index-two cover determinant quotient.
4. On arbitrary tau=a+i*b, the scalar eta evaluation reduces to a
   true first Kronecker limit for the original Fourier Epstein lattice.
5. The first Kronecker limit splits into:
   (a) original lattice reindex and Mellin/Epstein identification,
   (b) analytic continuum/Gamma/zeta Laurent constants,
   (c) the shifted integer row remainder and its uniform p->1 limit,
   (d) the nonreal q-Lambert/Dedekind eta product constant.

The iteration addresses **5(c) and 5(d)**. It does not bypass cuts
(1)-(3) or claim that 5(a)-(b) are complete in arbitrary modulus.

## New mathematical/source-level producers (same original branch)

### A. Actual complex Lambert identity

`RequestProject/Jorgenson/ForwardEllipticComplexLambert.lean`

For **any complex** q with norm < 1, independently prove absolute
summability of the double series

```
D(m,k) = q^((m+1)*(k+1))/(k+1).
```

A two-geometric-series majorant bounds its absolute value by
`|q|^(m+1)*|q|^k`. The genuine complex logarithm Taylor series,
geometric column sums, and Fubini then yield

```
sum_(k>=1) q^k/[k*(1-q^k)]
 = -sum_(m>=1) Complex.log(1-q^m).
```

This is not the pre-existing positive-real square nome identity:
there is **no restriction on arg(q)**, essential for the original
shift `-m*a` when a != 0.

### B. The real part and actual Dedekind eta

`RequestProject/Jorgenson/ForwardEllipticComplexLambertEta.lean`

Proves the two sides above independently summable, then passes
the **real part** through each actual tsum. Specializes

```
q = exp(2*pi*i*(a+i*b)), b>0
eta_q(m, a+i*b) = q^(m+1)
```

using the original `ModularForm.eta_q_eq_pow`. The genuinely
constructed eta product and the log of its actual norm give

```
sum_(m>=1) Re[q^m/(m*(1-q^m))]
 = -log|eta(a+i*b)| - pi*b/12.
```

The `pi*b/12` comes from Dedekind eta's original `q^(1/24)`
factor, not an adjustable normalization.

### C. Connection to actual shifted Fourier rows

`RequestProject/Jorgenson/ForwardEllipticOriginalRowEta.lean`

Uses the already existing
`ForwardEllipticGeneralKroneckerRows.originalEllipticPositiveRow_residual_eq_nome`
for each ORIGINAL row with spectral shift `-m*a` and period
`m*b`. The source proves the m-row remainder is summable, and its
**true two-sided** sum has target evaluation

```
R_m(1) =
 sum_(n in Z) [(n-m*a)^2+(m*b)^2]^(-1) - pi/(m*b),

2*sum_(m>=1) R_m(1)
 = -4*pi/b*log|eta(a+i*b)| - pi^2/3.
```

This is an equality at the **fixed exponent 1**, not the full
s->1 Laurent limit. It uses no free Epstein constant.

### D. Uniform *fractional-shift* spectral kernel estimate

`RequestProject/Jorgenson/ForwardEllipticFractionalShiftBound.lean`

For the genuine reciprocal-quadratic kernel

```
f_(r,p)(x) = (1/(r^2+x^2))^p, r>=1, p>1/2,
0 <= theta <= 1,

S_theta(p) =
 sum_(n>=0) f(n+theta) +
 sum_(n>=0) f(n+1-theta),
J(p) = integral_(0,infty) f(x)dx,
```

prove entirely from original-kernel antitonicity and Mathlib's
ordinary half-line sum/integral comparisons that

```
2*sum_(n>=1) f(n) <= S_theta(p)
                  <= 2*sum_(n>=0) f(n),
sum_(n>=1) f(n) <= J(p) <= sum_(n>=0) f(n).

|S_theta(p)-2*J(p)| <= 2*f(0) = 2*(1/r^2)^p.
```

For p>=3/4 this implies

```
|S_theta(p)-2*J(p)| <= 2/r^(3/2).
```

This is shift-UNIFORM on the **entire fractional interval** and
does not invoke an assumed bounded-variation inequality or a
hypothetical spectral row constant. It is a particularly economical
replacement for the square-only monotone row argument.

### E. Continuity and Tannery for true fractional-frequency shifts

`RequestProject/Jorgenson/ForwardEllipticFractionalShiftContinuity.lean`

Uses `theta_m=Int.fract(-(m+1)*a)`, the actual Fourier frequency
scale `r_m=(m+1)*b`, and the two HALF-lattice sums above.

For b>=1, the previous bound applies to every m>=0. Fixed
fractional row continuity at p=1 follows from the genuine kernel
continuity and a fixed p=3/4 summable comparison; the previously
constructed real continuum Gamma row gives integral continuity.
The p-uniform `2/(m+1)^(3/2)` majorant then supplies Tannery
convergence of the original fractional-frequency remainder at p=1.

Important limitations, kept explicit:
- For arbitrary b>0, finitely many m may have r_m<1. A finite-prefix/
  tail split still needs to be attached, unless a direct all-r
  shift-uniform bound is proved.
- The REAL fractional representation must still be shown to equal
  the original `n : Z` lattice row by the **integer-floor reindexing**.
  The fractional result is not silently substituted for that object.
- The generalized original Epstein decomposition, Gamma/zeta Laurent
  expansion and normalized Mellin/Dirichlet match still require their
  own attachment before the first Kronecker limit is complete.

## Further original-integer reindexing producer

### F. Actual integer-indexed Epstein row and floor reindexing

`RequestProject/Jorgenson/ForwardEllipticOriginalIntegerShift.lean`

Separately defines the genuine `Z`-indexed reciprocal-quadratic row,
proves both half-lattice summability statements, and uses the actual
`tsum_of_nat_of_neg_add_one`, the EVENNESS of the original kernel,
`Equiv.addRight` integer-translation reindexing, and
`Int.fract_add_floor` to identify the original row at ANY real shift
u with `S_(fract u)`. No eta, Kronecker, or spectral determinant
constant enters the reindexing.

Consequently the phase-uniform bound and the `p->1` Tannery
construction apply to the **literal original integer Fourier row**
when b>=1. This closes Stage S1 as a SOURCE-LEVEL proof candidate,
subject to eventual Lean checking.

## Precise next analytic critical path

**Stage S1: candidate constructed, uncompiled.** Pair `Z` into the
two genuine positive half-lattices, prove integer translation
invariance, and identify the shifted original Fourier row with
`theta_m=fract(-m*a)`. See producer F. Do not count this as
a certified Lean milestone.

**Stage S2**: Extend the b>=1 Tannery result to all b>0 by choosing
`M>=1/b`, proving the finite initial rows continuous individually
and dominating the tail by `C_b*m^(-3/2)`.

**Stage S3**: Combine this with the original positive-`m`
Epstein lattice reindex and explicit continuum scaling

```
I_m(s) = sqrt(pi)*Gamma(s-1/2)/Gamma(s)*(m*b)^(1-2*s)
```

to prove the true first Kronecker finite part:

```
E_tau(s) - (pi/b)/(s-1)
 -> (2*pi/b)*(EulerGamma-log(2*b)-2*log|eta(tau)|).
```

Both the `b^(-1)` pole and the `-pi^2/3` cancellation from the
row correction are essential.

**Stage S4**: Match this genuine Epstein function to the constructed
arbitrary-tau area-one Mellin/functional-equation zeta, derive its
derivative at zero, and obtain the ORIGINAL raw Euclidean scalar
spectral determinant

```
det' Delta_raw(1,tau) = b^2*|eta(tau)|^4;
det' Delta_unit_area(1,tau) = b*|eta(tau)|^4.
```

Use the actual index-two covering determinant quotient to derive
all three twisted spin constants (keeping scalar zero modes and
the spin zero-mode-free normalization distinct). Establish elliptic
`a(1)=0` only after its full operator/Quillen normalization is
identified; do not declare it from a scalar eta value alone.

## Independent geometric/spectral/metric bisection cuts (UNCHANGED)

**Compact genus-two original family:** The explicit hyperelliptic
affine and infinity charts and local node algebra do not themselves
give a proper compact analytic family, transported INTEGRAL
symplectic A/B marking, true A/B periods, corrected Fay plumbing
coordinate, finite-period constant and transported even spin
characteristic. Central t=0 integral alone is insufficient.

**Nonseparating scalar/spin plumbing:** Actual closed operators on
plumbed surfaces, uniform heat traces, low eigenvalues, zeta
derivatives and their matched asymptotic coefficient must be
constructed. An elliptic flat-cover identity is not a genus-two
plumbing asymptotic.

**Quillen/Faltings global norm:** Actual determinant-of-cohomology
theta-line identification, Quillen curvature on its ORIGINAL line,
canonical Faltings Green/residue/Serre metric in a common frame,
one-fibre scale comparison and exact `2*pi` factors remain open.
A record field asserting the metric equation is not its proof.

**Genus-zero constant and final recurrence:** Original sphere
scalar/spin eigenvalues, multiplicities, genuine zeta derivatives
and normalization; then a truly geometric Theorem 3.13 recurrence
and the Deligne/Mumford/Quillen isometry remain missing.

**Status:** Complex Lambert evaluation, actual eta normalization,
fixed-exponent original shifted-row summation, shift-uniform fractional
bounds, and integer-floor reindexing/Tannery for b>=1 have
source-level candidates. The finite-prefix extension to all b>0,
the complete original Kronecker/Epstein Laurent constant and the
global geometric/spectral/metric branches remain open.
Jorgenson's full paper-level theorem is **not complete**.
No files in this iteration have a new Lean compilation receipt;
none is labelled checked.
