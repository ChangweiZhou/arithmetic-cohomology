module

public import RequestProject.Mumford.OriginalS6ChartRefinementCocycle
public import RequestProject.Mumford.OriginalS6OmegaDivisorProductCocycle
public import RequestProject.Mumford.OriginalS6HeightOneIntrinsicSectionGroupoid

/-!
# G1.9: BOTH genuine original Cartier outer multiplication restrictions

Earlier G1.9 built the mixed original intersection atlas but its two
OUTER restriction multiplications were not connected to real chart
section multiplication. We now use the preceding two new modules:

* `OriginalS6ChartRefinementMultiplication` constructs the ACTUAL
  restriction map on compatible original section tuples and proves
  `res(s*t)=res(s)*res(t)` on all section elements.
* `OriginalS6ChartRefinementCocycle` proves from
  `lineTransition_res` and the true Cartier pullback that the
  ORIGINAL omega and omega² cocycles meet exactly the required
  transition restriction equations on the a/b pairwise cover.

This file specializes those generic results to the ORIGINAL
geometric finite Cartier divisor E on the original LCI curve C.

The four genuine R-linear/B-linear section maps are:

    P(a) -> P(left-intersection)
    T(a) -> T(left-intersection),
    P(b) -> P(right-intersection)
    T(b) -> T(right-intersection),

where P is the actual restricted omega sheaf, T its ACTUAL square,
and every component is the literal restriction of a geometric
section of E, not a selected determinant scalar.

The central theorems prove the TRUE chart multiplication squares
for BOTH outer restriction arrows at two strengths:

(1) the actual identity of product chart sections on EACH refined
    overlap, proved by map_mul of the REAL structure sheaf;
(2) the equality of B-linear maps out of the ACTUAL tensor product
    using the existing `originalOmegaChartMultiplication_tmul`
    and the native TensorProduct.ext' theorem.

No comparison of Picard classes, local norm line, or abstract
Mumford section is a premise.

The final still-missing geometric identification is that the
canonical intrinsic original sheaf section-change arrows
`originalOmegaAtlasSectionChange` for a→mixed and
swap(mixed)→b coincide with these concrete restriction maps
after identifying the two chart presentations on the common
refinement. This cannot be deduced from the product-square
identity alone. After that identification the native
`extendedInsertion_multiplication_square` can transfer both
outer squares to the true B_v-algebra and native positive norm.

All new declarations are source candidates; no Lean/Lake/CI.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalSeparated : C.X.IsSeparated :=
  ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
    C.toProjectiveFlatRelativeCurve

private noncomputable abbrev left := twoAtlasLeftAffineFrames C a b
private noncomputable abbrev right := twoAtlasRightAffineFrames C a b

/-- Actual left outer omega-chart section restriction from the
ORIGINAL a-atlas to its literal pairwise-intersection left frames. -/
noncomputable def originalOmegaLeftChartRestriction :
    ChartSec (originalDivisorOpens C E a) (originalOmegaCocycle C E a) ⊤
      →ₗ[Γ(E.D, ⊤)]
    ChartSec (originalDivisorOpens C E (left C a b))
      (originalOmegaCocycle C E (left C a b)) ⊤ :=
  chartRefinementSections
    (originalDivisorOpens C E a)
    (originalDivisorOpens C E (left C a b))
    Prod.fst
    (fun ij => E.ι.preimage_mono (inf_le_left :
      twoAtlasOpens C a b ij ≤ a.U ij.1))
    (originalOmegaCocycle C E a)
    (originalOmegaCocycle C E (left C a b))
    (originalLeftDivisorOmegaCocycle_refines C E a b)

/-- Actual omega² section restriction on the SAME left outer
arrow, with the squared cocycle forced by the same omega frame. -/
noncomputable def originalOmegaSquaredLeftChartRestriction :
    ChartSec (originalDivisorOpens C E a) (originalOmegaSquaredCocycle C E a) ⊤
      →ₗ[Γ(E.D, ⊤)]
    ChartSec (originalDivisorOpens C E (left C a b))
      (originalOmegaSquaredCocycle C E (left C a b)) ⊤ :=
  chartRefinementSections
    (originalDivisorOpens C E a)
    (originalDivisorOpens C E (left C a b))
    Prod.fst
    (fun ij => E.ι.preimage_mono (inf_le_left :
      twoAtlasOpens C a b ij ≤ a.U ij.1))
    (originalOmegaSquaredCocycle C E a)
    (originalOmegaSquaredCocycle C E (left C a b))
    (originalLeftDivisorOmegaSquaredCocycle_refines C E a b)

/-- The second, independent original atlas b restricts its
ACTUAL omega-chart sections to the right intersection frames. -/
noncomputable def originalOmegaRightChartRestriction :
    ChartSec (originalDivisorOpens C E b) (originalOmegaCocycle C E b) ⊤
      →ₗ[Γ(E.D, ⊤)]
    ChartSec (originalDivisorOpens C E (right C a b))
      (originalOmegaCocycle C E (right C a b)) ⊤ :=
  chartRefinementSections
    (originalDivisorOpens C E b)
    (originalDivisorOpens C E (right C a b))
    Prod.snd
    (fun ij => E.ι.preimage_mono (inf_le_right :
      twoAtlasOpens C a b ij ≤ b.U ij.2))
    (originalOmegaCocycle C E b)
    (originalOmegaCocycle C E (right C a b))
    (originalRightDivisorOmegaCocycle_refines C E a b)

/-- The right outer omega² coefficient map is exactly the
restriction of the genuine product cocycle of the b-frames. -/
noncomputable def originalOmegaSquaredRightChartRestriction :
    ChartSec (originalDivisorOpens C E b) (originalOmegaSquaredCocycle C E b) ⊤
      →ₗ[Γ(E.D, ⊤)]
    ChartSec (originalDivisorOpens C E (right C a b))
      (originalOmegaSquaredCocycle C E (right C a b)) ⊤ :=
  chartRefinementSections
    (originalDivisorOpens C E b)
    (originalDivisorOpens C E (right C a b))
    Prod.snd
    (fun ij => E.ι.preimage_mono (inf_le_right :
      twoAtlasOpens C a b ij ≤ b.U ij.2))
    (originalOmegaSquaredCocycle C E b)
    (originalOmegaSquaredCocycle C E (right C a b))
    (originalRightDivisorOmegaSquaredCocycle_refines C E a b)

/-- FIRST genuine original OUTER square at whole section level:
the true omega² Cartier chart product restricted from a to
the left intersection equals the product of separately
restricted original omega chart sections. -/
theorem originalOmegaLeftChartRestriction_mul
    (s t : ChartSec (originalDivisorOpens C E a)
      (originalOmegaCocycle C E a) ⊤) :
    originalOmegaSquaredLeftChartRestriction C E a b
      (chartSecMul (originalOmegaChartProduct_transitions C E a) s t) =
    chartSecMul
      (originalOmegaChartProduct_transitions C E (left C a b))
      (originalOmegaLeftChartRestriction C E a b s)
      (originalOmegaLeftChartRestriction C E a b t) := by
  exact chartRefinementSections_mul
    (originalDivisorOpens C E a)
    (originalDivisorOpens C E (left C a b))
    Prod.fst
    (fun ij => E.ι.preimage_mono (inf_le_left :
      twoAtlasOpens C a b ij ≤ a.U ij.1))
    (originalOmegaCocycle C E a)
    (originalOmegaCocycle C E a)
    (originalOmegaSquaredCocycle C E a)
    (originalOmegaCocycle C E (left C a b))
    (originalOmegaCocycle C E (left C a b))
    (originalOmegaSquaredCocycle C E (left C a b))
    (originalLeftDivisorOmegaCocycle_refines C E a b)
    (originalLeftDivisorOmegaCocycle_refines C E a b)
    (originalLeftDivisorOmegaSquaredCocycle_refines C E a b)
    (originalOmegaChartProduct_transitions C E a)
    (originalOmegaChartProduct_transitions C E (left C a b)) s t

/-- SECOND genuine original outer restriction square, now for
the independent b-atlas and its right intersection presentation. -/
theorem originalOmegaRightChartRestriction_mul
    (s t : ChartSec (originalDivisorOpens C E b)
      (originalOmegaCocycle C E b) ⊤) :
    originalOmegaSquaredRightChartRestriction C E a b
      (chartSecMul (originalOmegaChartProduct_transitions C E b) s t) =
    chartSecMul
      (originalOmegaChartProduct_transitions C E (right C a b))
      (originalOmegaRightChartRestriction C E a b s)
      (originalOmegaRightChartRestriction C E a b t) := by
  exact chartRefinementSections_mul
    (originalDivisorOpens C E b)
    (originalDivisorOpens C E (right C a b))
    Prod.snd
    (fun ij => E.ι.preimage_mono (inf_le_right :
      twoAtlasOpens C a b ij ≤ b.U ij.2))
    (originalOmegaCocycle C E b)
    (originalOmegaCocycle C E b)
    (originalOmegaSquaredCocycle C E b)
    (originalOmegaCocycle C E (right C a b))
    (originalOmegaCocycle C E (right C a b))
    (originalOmegaSquaredCocycle C E (right C a b))
    (originalRightDivisorOmegaCocycle_refines C E a b)
    (originalRightDivisorOmegaCocycle_refines C E a b)
    (originalRightDivisorOmegaSquaredCocycle_refines C E a b)
    (originalOmegaChartProduct_transitions C E b)
    (originalOmegaChartProduct_transitions C E (right C a b)) s t

/-- The FIRST real B-linear outer multiplication square,
not only a chartwise coordinate equation, on the ACTUAL
tensor product of original Cartier omega-section modules. -/
theorem originalOmegaLeftChartRestriction_linearSquare :
    (originalOmegaSquaredLeftChartRestriction C E a b).comp
      (originalOmegaChartMultiplication C E a).toLinearMap =
    (originalOmegaChartMultiplication C E (left C a b)).toLinearMap.comp
      (TensorProduct.map
        (originalOmegaLeftChartRestriction C E a b)
        (originalOmegaLeftChartRestriction C E a b)) := by
  apply TensorProduct.ext'
  intro s t
  change
    originalOmegaSquaredLeftChartRestriction C E a b
      (originalOmegaChartMultiplication C E a
        (s ⊗ₜ[Γ(E.D, ⊤)] t)) =
    originalOmegaChartMultiplication C E (left C a b)
      (originalOmegaLeftChartRestriction C E a b s ⊗ₜ[Γ(E.D, ⊤)]
        originalOmegaLeftChartRestriction C E a b t)
  rw [originalOmegaChartMultiplication_tmul,
    originalOmegaChartMultiplication_tmul]
  exact originalOmegaLeftChartRestriction_mul C E a b s t

/-- The SECOND real B-linear outer multiplication square,
this time on the independent b atlas and right-intersection
geometric Cartier section modules. -/
theorem originalOmegaRightChartRestriction_linearSquare :
    (originalOmegaSquaredRightChartRestriction C E a b).comp
      (originalOmegaChartMultiplication C E b).toLinearMap =
    (originalOmegaChartMultiplication C E (right C a b)).toLinearMap.comp
      (TensorProduct.map
        (originalOmegaRightChartRestriction C E a b)
        (originalOmegaRightChartRestriction C E a b)) := by
  apply TensorProduct.ext'
  intro s t
  change
    originalOmegaSquaredRightChartRestriction C E a b
      (originalOmegaChartMultiplication C E b
        (s ⊗ₜ[Γ(E.D, ⊤)] t)) =
    originalOmegaChartMultiplication C E (right C a b)
      (originalOmegaRightChartRestriction C E a b s ⊗ₜ[Γ(E.D, ⊤)]
        originalOmegaRightChartRestriction C E a b t)
  rw [originalOmegaChartMultiplication_tmul,
    originalOmegaChartMultiplication_tmul]
  exact originalOmegaRightChartRestriction_mul C E a b s t

end ArithCoh.Mumford.OriginalS6Divisor
