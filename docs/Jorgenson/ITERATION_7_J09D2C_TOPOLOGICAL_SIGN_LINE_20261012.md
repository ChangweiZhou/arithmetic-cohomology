# Jorgenson — Iteration 7: real two-sheet covering atlas, continuous sign line, flat transitions

**Date:** 2026-10-12  
**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Only existing branch:** `jorgenson/branch`  
**Starting head:** `12f0a72d0f44513c626427a33516d341927a1eb0`  
**Constraints honored:** NO Lean/Lake compilation, tests, CI, Actions or new branch.

This is the iteration-7 mathematical/source proof handoff. The
append-only master ledger is `REMAINING_GAPS_LIVE.md`.
All eight new Lean source files are explicitly **UNCOMPILED PROOF
CANDIDATES**: static source inspection is NOT Lean elaboration, proof
verification, or a kernel certificate.

## Reverse bisection: J09d2c genuine line topology

```
Canonical genus-one Jorgenson Quillen a(1)=0 [J09e/J10 OPEN]
 <- actual closed twisted spin dbar and Hilbert adjoint [J09d3 OPEN]
    <- actual smooth/holomorphic flat sign-associated complex line,
       smooth sections and C1/C2 differential graph [J09d2c remainder]
       <- FULL inverse-continuous associated-line LOCAL FRAMES and
          VectorBundle/FiberBundle/holomorphic atlas [OPEN]
       <- continuous original physical-cover local sign frames,
          unique complex fibre coordinates [ITERATION 7 SOURCE]
       <- continuous ±1 overlaps and honest Čech cocycle [SOURCE]
       <- locally constant transitions and ZERO local derivatives [SOURCE]
       <- original physical covering IsCoveringMap and Bool charts [SOURCE]
       <- original sign-associated set quotient/projection [iteration 6]
       <- original 2-point nontrivial physical deck kernel [iteration 6]
    <- canonical Hermitian norm and normalized/physical area L2 [SOURCE]
       <- automatic norm measurability for continuous sections [ITERATION 7]
    <- original first-order Wirtinger symbol/factor-four relation
       and zeta(0)=0 cancellation [iteration 6 SOURCE]
```

The new proof sources do **not** infer a global Mathlib VectorBundle
instance merely from a continuous bijection on each fibre. They
construct genuine topological input and identify the exact remaining
inverse-continuity/holomorphic gluing and closed operator producers.

## A. Topological covering map from ACTUAL original period quotients

`ForwardSpinCoverPhysicalCoveringAtlas.lean` applies a verified
Mathlib **general topological covering theorem**, not an assumption
that original two-point fibres automatically constitute a covering.
The old physical map

```
P_c : C/Lambda_cover,c -> C/Lambda_base
```

was already constructed from original complex periods `(2,tau)`,
`(1,2tau)`, `(2,1+tau)` with exact kernel `{0,delta_c}` and
surjectivity. The physical quotient is COMPACT through its genuine
homeomorphism to the compact two-torus; the original base quotient
is HAUSDORFF. Thus continuous surjective `P_c` is a quotient map.
Its independently PROVED two-element deck kernel is DISCRETE.

The genuine Mathlib theorem

`Topology.IsQuotientMap.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom`

turns these hypotheses into `IsAddQuotientCoveringMap` and hence
`IsCoveringMap P_c`. Its `IsEvenlyCovered` neighborhoods and
`IsLocalHomeomorph` endpoint are exposed for every original
base point. Unlike the earlier exact-fibre statement, this
supplies actual OPEN local evenly-covered neighborhoods.

## B. REAL two-sheeted local trivializations, correctly indexed

`ForwardSpinCoverPhysicalTwoSheetCharts.lean` constructs an
actual equivalence for each ORIGINAL geometric base point y,

```
  (P_c)^(-1){y}  ≃ Bool ,
```

using the old geometric physical lift `x_y` and nontrivial deck
translate `x_y+delta_c`. A full left/right inverse proof uses
the old exact two-sheet theorem and `delta_c != 0`. Discreteness
of the fibre follows from the new ACTUAL topological covering,
upgrading the equivalence to a HOMEOMORPHISM.

Composing with the Mathlib `IsEvenlyCovered.toTrivialization`
gives a concrete ORIGINAL covering local trivialization

```
 Bundle.Trivialization Bool P_c
```

whose open baseSet contains each chosen original base point y.
The labels false/true are the two physically proven sheets;
the diagonal-case shear is the old actual x/y/diagonal
primitive-period convention, not an arbitrary external label.

## C. Canonical topology, projection and Hermitian norm on true sign line

`ForwardSpinAssociatedTopologicalLine.lean` equips the ORIGINAL
associated-sign quotient

```
E_c = (X_cover,c × C) / ((x,v)~(x+delta_c,-v))
```

with Mathlib's canonical quotient topology. The honest class
map `X_cover×C -> E_c` is a QUOTIENT MAP. Its genuine
projection `E_c -> X_base` and the independently descended
fibre norm `[x,v] -> |v|` are proved CONTINUOUS using that
quotient-map universal property, not a target metric axiom.

The source separately defines continuous associated sections
as actual continuous maps from the original geometric base to
the genuine quotient total space preserving its projection.
It proves every continuous physical-cover deck-odd function
descends to such a CONTINUOUS section without supposing that
the earlier arbitrary global first-cover lift is continuous.

This is a genuinely topological total space and section type.
It is not yet packaged as a fully locally trivial Mathlib
topological complex VECTOR BUNDLE.

## D. Original normalized/physical L² regularity premise removed

`ForwardSpinAssociatedContinuousNorm.lean` supplies a shortcut
independent of the remaining local full bundle atlas.

For genuine continuous physical deck-odd `f`, the old ORIGINAL
Hermitian norm equality is

```
    |s_f(P_c(x))|² = |f(x)|².
```

The RHS is continuous on the actual physical covering quotient.
Since the original `P_c` is a QUOTIENT MAP, the base squared-norm
function is itself CONTINUOUS and therefore AEMeasurable. The old
conditional L² equality consequently becomes unconditional for
continuous odd physical functions, with both:

```
∫_base |s_f|² dmu_base,norm =
    ∫_cover |f|² dmu_cover,norm,

∫_cover |f|² dA_cover =
    2 * ∫_base |s_f|² dA_base.
```

The factor of TWO is inherited from the earlier actual physical
area pushforward, not from an eta/Quillen field.

`ForwardSpinAssociatedTopologicalLine.lean` further proves
automatic continuity/measurability of the Hermitian squared
norm for EVERY genuinely continuous associated section of
the canonical quotient total space, even when not presented
as the descent of a chosen continuous odd function.

## E. TRUE local sign frames and ±1 transitions

`ForwardSpinAssociatedLocalFrames.lean` pulls the false/true
physical covering sheets back continuously along the actual
Bool-labelled local trivializations on open subsets of the
original base. It proves:

* Both continuous sheets project to the original base point.
* They are DISTINCT and differ by the unique actual deck shift.
* The original geometric associated-sign local frame
  `(z,v)->[sheet_false(z),v]` is CONTINUOUS.
* Each associated fibre over the local open base has a
  UNIQUE complex coordinate in that chosen genuine frame.
* The frames over two overlaps differ by multiplication by
  +1 or -1, determined by the original physical sheet lifts.

`ForwardSpinAssociatedFlatTransitions.lean` proves the
same-sheet coincidence locus and the deck-difference locus
are COMPLEMENTARY CLOSED sets in each original chart overlap.
Hence BOTH are OPEN. The resulting genuine sign transition
function `g_ij(z)∈{+1,-1}` is CONTINUOUS and locally constant
in its source real topology; it is not merely an assigned
theta-characteristic multiplier.

`ForwardSpinAssociatedFlatCocycle.lean` proves the ACTUAL
triple-overlap Čech identity

```
      g_ij(z) * g_jk(z) = g_ik(z)
```

from local frame equalities and UNIQUE original geometric
fibre coordinates, without a supplied cocycle hypothesis.

`ForwardSpinAssociatedUnitaryFlatTransition.lean` proves
`|g_ij|=1`, `g_ij!=0`, and
`|g_ij*v|=|v|`, agreeing with the genuine associated
Hermitian fibre norm. It proves local constancy explicitly
from the original clopen deck-sheet partition. Along ANY
continuous complex-parametrized path in a chart overlap,
the scalar transition has complex derivative ZERO.
This is important first-order flat-`dbar` compatibility input,
but it does not itself construct the CLOSED geometric `dbar`
operator or its Hilbert adjoint.

## Eight new Lean source modules

1. `ForwardSpinCoverPhysicalCoveringAtlas.lean`
2. `ForwardSpinAssociatedContinuousNorm.lean`
3. `ForwardSpinAssociatedTopologicalLine.lean`
4. `ForwardSpinCoverPhysicalTwoSheetCharts.lean`
5. `ForwardSpinAssociatedLocalFrames.lean`
6. `ForwardSpinAssociatedFlatTransitions.lean`
7. `ForwardSpinAssociatedFlatCocycle.lean`
8. `ForwardSpinAssociatedUnitaryFlatTransition.lean`

**Source-only static audit:** 69 definitions/theorem/structure
declarations across the eight new files. A read-only lexical
audit found no `sorry`, `admit`, `axiom`, duplicate declaration
names, unterminated comments, or unbalanced brackets. A
nonexistent Mathlib continuous-map import was removed in the
same ORIGINAL branch after checking the pinned Mathlib paths;
the remaining queried imports exist at the pinned release.
No compilation or kernel certification was performed.

## Remaining mathematical gaps after Iteration 7

| ID | Required original mathematical producer | Status |
| --- | --- | --- |
| J09d2c1 | Original geometric physical cover `IsCoveringMap`, exact Bool 2-sheet local charts, continuous associated sign quotient/projection/norm, continuous local frames | SOURCE CANDIDATES constructed, UNCOMPILED |
| J09d2c2 | Genuine locally constant unitary sign transitions and triple-overlap cocycle; automatic base Hermitian norm measurability and factor-two physical L² identity for continuous sections | SOURCE CANDIDATES constructed, UNCOMPILED |
| **J09d2c3** | Prove local associated frame `(U×C)->(E_c|U)` has a **continuous inverse**, package full topological complex line as Mathlib `FiberBundle`/`VectorBundle`, then construct compatible smooth/holomorphic trivializations and holomorphic sections | **OPEN — FIRST REMAINING ORIGINAL GEOMETRIC CUT** |
| **J09d3** | Build actual closed `dbar` on original sign line's C¹/smooth sections, its Hilbert adjoint, prove operator graph equality with geometric deck-odd covering Laplacian and factor-four convention | **OPEN**, although first-order Fourier symbol, zero-mode-free determinant scaling and flat transition derivative-zero are source candidates |
| J09e / J10 | Canonical Quillen/Serre spin determinant-line frame, genuine L² cohomological zero-mode normalization and genus-one `a(1)=0` | **OPEN** |
| J11–J14 | Actual genus-two compact plumbing family, integral symplectic periods/marking and matched scalar/spin heat/zeta asymptotics | **OPEN** |
| J15–J17 | Global canonical Quillen–Faltings curvature/metric, genuine genus-zero spectral constant, one-node recurrence and final Jorgenson/DRR isometry | **OPEN** |

**Next step:** The covering and flat transition cocycle now exist at
source level. Prove inverse continuity for the original sign-line
local frames by using the *quotient map restricted over each open*
`U` and its actual Bool covering trivialization. In a local
two-sheet coordinate `(z,b,v)`, the proposed continuous inverse
coordinate is `(z, (-1)^b v)`; check it is invariant under
the physical deck/sign action, then descend it through the actual
quotient topology. Package `FiberBundle`/`VectorBundle` only
after that HOMEOMORPHISM proof, then construct local C¹/C²
spin-section differential and its closed geometric graph.
Do not repeat the scalar eta calculation.
