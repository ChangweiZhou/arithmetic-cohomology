# Selected genus-three iterations VIII–X

This iteration formalizes the proof-relevant parts of the three supplied research bundles. It does not claim a stable arithmetic family, an actual Hodge lattice comparison, or a genus-three BMY theorem. The previous iteration VII passed its full frozen 9,746-job build and was pushed as `5c8a85ee7b5408b65a8454c55d36268cc36f9187` before this Lean work began. The seventh-round receipt refers to its recorded source snapshot; it does not cover later disjoint analytic work.

## VIII: uniform roots and actual residue bounds

`HodgeUniform/Equation.lean` defines the actual affine quartic

\[
F_k(x,y)=(k^2-1)y^4-y^3-2k^2xy^2-(x^3+2x+3)y-(x^2+1)^2
\]

and its actual y derivative. With `t=1/sqrt(k)`, polynomial coordinate identities identify the central chart `x=u*t², y=t*v` and the side chart `x=i+u*t², y=z*t⁴`. Every division/cancellation theorem requiring a nonzero parameter states that requirement.

`Roots.lean` proves existence and uniqueness of a root in each prescribed side or center disc, uniformly for `0≤t≤1/20`, `‖u‖≤1/10`. These are applications of the already kernel-proved Banach contraction theorem, with coefficient majorants derived from the actual polynomial. In particular, the center root is **constructed**, rather than postulated as a Rouché/implicit-function input. The central contraction uses radius `1/5` and factor `9/10`; the side contraction uses radius `1/20` and factor `1/10`.

`Derivatives.lean` proves nonvanishing and bounds on the actual derivatives throughout those coordinate regions, including the conjugate patch. It constructs three roots of the unscaled actual equation for positive `t`. No holomorphic atlas or compact curve is constructed by these pointwise root theorems.

`Residues.lean` derives the evaluation determinant separation `‖scaled numerator‖>3/2`, and hence

\[
\left\|\det\left(\frac{(x,y,1)}{F_{k,y}}\right)\right\|>\frac{3t^2}{400}
\]

on the prescribed three-patch product. It defines a measurable coordinate patch and applies the genuine integral Andréief theorem from VII to the actual residue coefficient functions. From pairwise integrability and a measured patch-volume bound it derives

\[
\Re\det G\ge \frac{243}{960000000000}\,t^{16}
=\frac{243}{960000000000}\,k^{-8}\quad(k\ge400).
\]

The constant is **one sixth** of the report's constant: only one ordered product of patches is used, retaining the Andréief factorial. The six-permutation improvement is unnecessary for the arithmetic slope and is not claimed. This result concerns a specified finite measure and integral Gram matrix; realizing that measure and patch area as the compact curve's Hodge pairing remains an explicit geometric obligation.

`FamilyBudget.lean` proves the logarithmic passage from a Gram bound to height control, the general fixed-family budget with explicit errors, and the denominator/frame calculation for rational parameters. `Closure.lean` connects the actual uniform residue Gram producer to the Noether/Wilms consumer, giving

\[
W-3D<-72\log k-6\log c+12C_H+4C_D+18\log2+36\log\pi,
\qquad c=\frac{243}{960000000000}.
\]

The metric/model comparison, boundary lower bound, arithmetic Noether equality and Wilms bound are **visible theorem arguments**. No structure containing these conclusions is introduced. A strict negative general height slope also gives a proved explicit height threshold for strict BMY.

## IX: genuine projective polynomial arithmetic

`RationalBoundary/Projective.lean` uses the already supplied candidate coefficients and proves the corrected expression

\[
\Delta_h(u,v)=100v^6 Q_h(u,v),\qquad
Q_h(u,v)=\sum_{j=0}^{15}(A_j/100)u^{2j}v^{30-2j}.
\]

It proves homogeneity of degrees 30 and 36, recovery of the affine candidate, and a complete kernel-checked projective modulo-11 certificate including the direction `v=0`. For every coprime integral pair, `11` does not divide `Q_h(u,v)`. Consequently, when `v≠0`, the actual integer form is nonzero and

\[
v_{11}(\Delta_h(u,v))=6v_{11}(v).
\]

This is a polynomial theorem. It neither identifies the form with the geometric stable boundary nor proves stable reduction at eleven. The ninth-round sharp `d-eta` exponent, Roth estimates, exact Sturm classification and compact analytic patch cover are not asserted as Lean results. The rational-frame logarithmic estimate is proved, but its global analytic lower-bound premise still needs a producer.

## X: exact cyclic-quartic geometry and uniform coercivity

`CyclicQuartic/Geometry.lean` defines the actual equation `w⁴=4x³+(x+z)²` and classifies **all affine singular points directly from its three equations**:

\[
(z,x,w)=(0,0,0)\quad\text{or}\quad(1/27,-1/9,0).
\]

It proves the three exact ramified coordinate transformations, the two directions of the proposed central normalization coordinate identity on the indicated open chart, and the nonvanishing projective-infinity partial. The standard cubic discriminant expression is evaluated on the coefficients; a universal ternary-resultant or global normalization theorem is not claimed.

`CyclicQuartic/BoundaryBudget.lean` proves, for every nonsingular integral pair and without a coprimality assumption,

\[
|u|+|v|\le29|u^3(v-27u)|,
\qquad u^2+v^2\le(29u^3(v-27u))^2.
\]

These are uniform arithmetic bounds, not a finite sample certificate. Stable gluing, cover-node thicknesses, fractional Hodge degree, identification of half this binary divisor as the stable boundary, the Faltings-delta graph asymptotic, and the predicted `W/D` limit are left unclaimed. The repeated graph coefficient arithmetic is not copied into a new module.

## Verification and source boundaries

See `VERIFICATION.json` and `KERNEL_AUDIT.log` for the frozen import closure, compiler hashes, exhaustive declaration/axiom audit and Lake scope. The scripts in the input bundles are evidence for selecting statements; no Python/SymPy result, floating-point quadrature, continued-fraction scan or native decision procedure is an assumption of the Lean proofs. The receipt records the exact frozen pre-publication source snapshot.

Frozen focused gate completed on 2026-10-08: **3,393 Lake jobs**, **113 kernel-checked declarations across nine implementation modules**; the local import closure, build configuration and compiler chain were unchanged. The exhaustive transitive axiom audit allows only `propext`, `Classical.choice`, `Quot.sound`. A full build of the concurrent DRR/analytic snapshot is a separate integration gate, not implied by this focused receipt.
