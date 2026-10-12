# Jorgenson — Iteration 5: J09d actual physical covering quotient and closed deck-odd operator

**Date:** 2026-10-12  
**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Only branch:** `jorgenson/branch`  
**Starting commit:** `44612c575e77bed6aae8c58fe9b4582fc249b154`  
**Source-only work:** NO Lean compilation, Lake, tests, CI, GitHub Actions or new branch.

This is the detailed, source-grounded iteration 5 bisection report.
The canonical cumulative status lives in `REMAINING_GAPS_LIVE.md`
and is appended separately. **All ten newly authored Lean modules
remain UNCOMPILED proof candidates**, not kernel-certified results.

## Backwards bisection: what J09d actually required

```
Jorgenson genus-one canonical spin Quillen value [J09e/J10 OPEN]
  <- closed geometric spin Dolbeault/Dirac graph + frame [J09d3 OPEN]
     <- actual associated flat spin line and equivariant sections [J09d2 OPEN]
        <- original physical double cover -> base quotient map [J09d1 PARTIAL]
        <- actual physical cover anti-invariant closed L² Laplacian
           [J09d0 NEW SOURCE CANDIDATE]
           <- closed odd physical-cover graph from true C² graph
              <- genuine physical cover Euclidean area L²
                 <- actual original x/y/diagonal period sublattices
                 <- reduced-to-physical z -> z/L homothety
              <- geometric deck homeomorphism / L² unitary
                 <- literal physical deck shift (1, tau, 1)
                 <- Fourier eigencharacter exactly x/y/diagonal parity
              <- existing reduced genuine complex C²/closed Laplacian
              <- existing weighted Fourier graph-domain decomposition
```

Previous iteration 4 only had a Fourier COEFFICIENT deck involution
and weighted-`ell²` graph estimates, not a geometric covering
quotient nor a closed odd operator. The present source adds those
genuine geometric objects.

## Actual original period lattice and physical deck

The physical coverings of `Lambda = Z+tau Z`, `tau=a+ib`, `b>0`,
retain their true primitive periods, rather than being silently
replaced by reduced rectangular Fourier model:

| Sector | Physical periods | Reduced modulus | Positive scale L | Deck shift |
| --- | --- | --- | --- | --- |
| x | `(2,tau)` | `tau/2` | `2` | `1` |
| y | `(1,2*tau)` | `2*tau` | `1` | `tau` |
| diagonal | `(2,1+tau)` | `(1+tau)/2` | `2` | `1` |

`ForwardSpinCoverPhysicalQuotient.lean` constructs
`originalCoverPhysicalCoordinatesHom c a b hb` on the literal
complex covering plane by `z -> flatComplexCoordinatesHom(A_c,B_c)(z/L_c)`.
The kernel is shown to be exactly the original two primitive
periods. This yields an actual quotient additive equivalence and
homeomorphism to the Fourier torus. The physical deck displacements
are proved to map to the nontrivial HALF primitive-period turn;
twice that displacement belongs to the physical covering lattice.

The original physical cover Euclidean cell Jacobian is

```
J_c = L_c² * Im(tau'_c) = 2*b .
```

`ForwardSpinCoverPhysicalL2.lean` pushes the ACTUAL Euclidean
unit parameter-cell Lebesgue measure through the physical covering
period-coordinate map and the original physical quotient projection.
The resulting **normalized Euclidean-area** measure is independently
shown to push forward to Haar on the Fourier torus. It gives
`originalCoverPhysicalL2Equiv` and a genuine physical covering
deck homeomorphism and L² unitary, not a free Hilbert isometry.

`ForwardSpinCoverPhysicalHomothety.lean` constructs the literal
quotient homeomorphism

```
  [z]_(Z L_c + Z L_c tau'_c) -> [z/L_c]_(Z + Z tau'_c)
```

and proves that it preserves both independently constructed
normalized quotient Euclidean-area measures, yielding the
corresponding original physical/reduced L² Hilbert equivalence.

## Physical closed scalar Laplacian: actual C² source

`ForwardSpinCoverPhysicalClosedGraph.lean` transports the
existing independently constructed REDUCED complex-period C²
differential graph by that geometric original quotient-area L²
unitary, with the precise Laplacian scale `1/L_c²`. It also
computes the same differential expression directly on original
covering-coordinate Fourier plane waves.

`ForwardSpinCoverPhysicalClosedSpectral.lean` identifies the
closure of this actual physical C² differential graph with
the complete signed Fourier spectral graph whose eigenvalues
are the ORIGINAL
`spinDoubleCoverIndexEigenvalue c a b (k0,k1)`.
It constructs `originalCoverPhysicalClosedLaplacian` from
the topological closure of the genuine differential-graph
submodule and states dense domain, closedness and
self-adjointness, consuming the established genuine Hilbert
diagonal theorems. The target operator is not defined from
an eta value or a desired determinant.

## Physical deck L² and odd closed operator

`ForwardSpinCoverDeckGeometricL2.lean` and
`ForwardSpinCoverDeckGeometricFourier.lean` transport actual
geometric half-period translations along a proved
Haar-measure-preserving equivalence, and identify the resulting
Fourier mode character with the old true signed-integer
cover parity/shear character. The actual original closed
quotient Fourier basis (rather than only a coefficient function)
has exact even/odd geometric deck eigenvalues.

`ForwardSpinCoverPhysicalOddL2.lean` proves involutivity of
this independently constructed physical-cover deck unitary,
defines closed physical deck-even and deck-odd Hilbert
submodules, and constructs their explicit
`(f + Df)/2` and `(f - Df)/2` projections, with decomposition.

`ForwardSpinCoverPhysicalOddClosed.lean` uses original physical
closed scalar Fourier coefficients to prove that the actual
closed scalar differential graph is deck invariant. In
particular the output is anti-invariant whenever the
operator input is anti-invariant. It constructs a restricted
closed graph on the physically **geometric** deck-odd L²
subspace and a genuine unbounded partial linear operator
`originalCoverPhysicalOddClosedLaplacian`, whose graph is
the proved restricted C² closure and is itself closed.

The word **closed** here refers to a source theorem about
the actual physical quotient C² closure and the derived
unbounded operator graph. It does **not** imply a new Lean
compiler/kernel receipt.

## Original base/spin plane-wave comparison

`ForwardSpinCoverPhysicalBaseProjection.lean` constructs
the actual cover-to-base real period coordinates:

```
x:        (u,v) -> (2u, v)
y:        (u,v) -> (u, 2v)
diagonal: (u,v) -> (2u+v, v).
```

They satisfy the literal original physical complex-plane
identity and define additive torus maps, with nonidentity
physical deck half-turn in their kernels.

The original genuine scalar Fourier base plane waves pull back
pointwise to the **even** covering modes, and the original genuine
half-characteristic spin/Floquet plane waves pull back to the
**odd** covering modes. The diagonal case keeps the original
shear and both half-index shifts. This is an actual wave-level
geometric comparison, not an equation of free spin constants.

## Source-only static audit

Ten new Lean files, **115 source declarations** (declaration count,
not certified theorem count). Read-only source inspection found:

- No `sorry`, `admit`, newly declared `axiom`, or declaration
  name duplicates within these ten files.
- Balanced source brackets and complete ordinary/block comments.
- One accidentally nested comment opener in
  `ForwardSpinCoverDeckGeometricFourier.lean` was repaired
  on the same original branch, without compilation.

This scan does not resolve tactic elaboration, imports,
unification, universe levels, or hidden typeclass issues.
No Lean, Lake or GitHub CI/Actions were run.

## What mathematically remains after iteration 5

**J09d2 — first unresolved ORIGINAL producer:**

1. Construct the full **two-sheeted geometric cover-to-base map**
   between the actual ORIGINAL physical complex quotient and
   base complex quotient. The period-coordinate group map
   is now present, but prove surjectivity, exact two-point
   deck kernel (not merely inclusion of deck half-turn), the
   induced geometric quotient map and its measure disintegration.
2. Construct the actual flat spin line associated to the
   nontrivial deck sign, with original transition/holonomy
   cocycle; construct its continuous/smooth/L² section spaces.
3. Prove the actual anti-invariant covering L² functions
   identify UNITARILY with spin sections with the correct
   factor of two between cover and base integrals.
4. Construct the actual twisted spin Dolbeault operator
   `delbar`, its adjoint and Laplacian, and prove its C²
   graph/closed graph is the newly constructed geometric
   deck-odd closed scalar operator with the correct factor
   `2`, `4`, or `2*pi` dictated by the source paper.

**J09e / J10 — canonical geometric metric:**

5. Construct the actual determinant-of-cohomology/
   spin-Serre frame and L² zero-mode norm on the original
   geometric quotient. Prove the genuine Quillen norm
   with the established scalar and three twisted spectral
   determinants, including all universal constants.
6. Obtain the genus-one normalization `a(1)=0`
   only after those canonical comparisons, not from a
   standalone eta-product or Fourier ratio.

**J11–J17 remain open:** physical proper genus-two
hyperelliptic/plumbing family, integral homology A/B
marking, normalized periods/Fay shift, transported
theta characteristic, matched compact closed scalar/spin
spectral degeneration, global Quillen/Faltings/Green
metric and curvature comparison, genus-zero spherical
determinant, one-node recurrence and final Jorgenson
bosonization/DRR isometry.

**Next iteration priority:** geometric two-sheeted base
quotient map with exact deck kernel, followed by associated
flat line and its L² section correspondence. Do not
repeat already constructed cover eta determinant calculations.
