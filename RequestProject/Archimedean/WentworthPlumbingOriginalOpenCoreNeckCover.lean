module

public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckOpenChart
public import RequestProject.Archimedean.WentworthPlumbingOriginalEmbeddedSeam
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalCompactness
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalHausdorff

set_option autoImplicit false

/-!
# OPEN ORIGINAL CORE COVER of the actual sewn compact Riemann-surface carrier

The original TWO compact complex-curve cut inclusions into the actual
global sewn quotient were proved continuous and injective from the
exact generated geometric seam relation.

Since the two original cut curve spaces are COMPACT and the
sewn quotient is HAUSDORFF, both inclusions are now CLOSED
EMBEDDINGS, without separately assuming original-chart coverage.

The correct surviving positive core is
  plusCore = complement(range(inclMinus)),
and the negative core similarly excludes the whole positive cut.
These sets are OPEN in the ACTUAL original sewn quotient. On
the positive core, only the genuine original positive cut curve
can represent a quotient point, and conversely for minusCore.

The previously embedded physical seam circle is exactly
  range(inclPlus) intersection range(inclMinus),
and lies in the OPEN image of the independently constructed
original holomorphic reciprocal neckPoint chart. Therefore:
  X_t^cut = plusCore UNION minusCore UNION neckChartImage.

This is a genuine three-way OPEN COVER of the whole
previously constructed compact Hausdorff global topological
sewing carrier, obtained from ORIGINAL curve geometry.

An analytic atlas still needs the original plus/minus chart
homeomorphisms transported to their open core subsets
and holomorphic transitions on all overlaps with the neck.
The open cover alone is not yet the final complex atlas.

SOURCE ONLY; no Lean/lake compilation, CI, or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance originalOpenCorePlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance originalOpenCoreMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ
local instance originalOpenCoreGluedTopology :
    TopologicalSpace pl.CutGlued := pl.gluedTopology

/-- The ORIGINAL positive compact cut curve embeds as a
CLOSED topological subset of the actual compact Hausdorff
sewn quotient, derived from its already proved original
compactness, continuous inclusion and no-collapse. -/
theorem OriginalBalancedCutPlumbing.inclPlus_isClosedEmbedding :
    IsClosedEmbedding pl.inclPlus := by
  letI : CompactSpace pl.plus.CutPoint :=
    pl.plus.cutPoint_compactSpace
  letI : T2Space pl.CutGlued :=
    pl.glued_t2Space
  exact pl.inclPlus_continuous.isClosedEmbedding
    pl.inclPlus_injective

/-- Likewise for the ORIGINAL negative compact cut curve;
neither curve is silently replaced by an abstract model annulus. -/
theorem OriginalBalancedCutPlumbing.inclMinus_isClosedEmbedding :
    IsClosedEmbedding pl.inclMinus := by
  letI : CompactSpace pl.minus.CutPoint :=
    pl.minus.cutPoint_compactSpace
  letI : T2Space pl.CutGlued :=
    pl.glued_t2Space
  exact pl.inclMinus_continuous.isClosedEmbedding
    pl.inclMinus_injective

/-- Open surviving region of the ORIGINAL positive component:
the complement of the whole ORIGINAL negative cut-image. -/
def OriginalBalancedCutPlumbing.plusCore : Set pl.CutGlued :=
  (Set.range pl.inclMinus)ᶜ

/-- Open surviving region of the ORIGINAL negative component:
the complement of the whole ORIGINAL positive cut-image. -/
def OriginalBalancedCutPlumbing.minusCore : Set pl.CutGlued :=
  (Set.range pl.inclPlus)ᶜ

/-- The genuine original plus core is OPEN in the sewn quotient;
this is stronger than saying its original curve chart source
is open in the original uncut complex fibre. -/
theorem OriginalBalancedCutPlumbing.plusCore_isOpen :
    IsOpen pl.plusCore :=
  pl.inclMinus_isClosedEmbedding.isClosed_range.isOpen_compl

/-- The original negative core is also OPEN in the actual
compact Hausdorff sewn quotient. -/
theorem OriginalBalancedCutPlumbing.minusCore_isOpen :
    IsOpen pl.minusCore :=
  pl.inclPlus_isClosedEmbedding.isClosed_range.isOpen_compl

/-- Both original cut surfaces jointly cover EVERY point
of the constructed sewn quotient; there are NO points added
outside the original curve points by taking the quotient. -/
theorem OriginalBalancedCutPlumbing.originalCuts_cover :
    Set.range pl.inclPlus ∪ Set.range pl.inclMinus = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  induction y using Quot.ind with
  | _ x =>
    cases x with
    | inl p => exact Or.inl ⟨p,rfl⟩
    | inr q => exact Or.inr ⟨q,rfl⟩

/-- Every point of the ORIGINAL minus cut also belonging to
the plus cut has an ACTUAL complex seam representative;
the previous closed-embedded-circle theorem identifies
the overlap exactly. -/
theorem OriginalBalancedCutPlumbing.intersection_eq_physical_seam :
    Set.range pl.inclPlus ∩ Set.range pl.inclMinus =
      Set.range pl.gluedSeamMap :=
  pl.gluedSeam_range_eq_inter.symm

/-- The TRUE physical balanced original seam circle lies
INSIDE the open original neckPoint chart. In particular
the two original core surfaces can be covered together
with a NEIGHBORHOOD of the seam rather than the seam alone. -/
theorem OriginalBalancedCutPlumbing.gluedSeam_range_subset_neck :
    Set.range pl.gluedSeamMap ⊆
      Set.range pl.neckPoint := by
  rintro y ⟨z,rfl⟩
  let zz : pl.NeckCoordinate :=
    ⟨z.val, pl.seamComplexCircle_subset_neck z.property⟩
  have hOuter : Real.exp a ≤ ‖zz.val‖ :=
    z.property.ge
  have hOriginal :
      pl.plusCutOfOuter zz hOuter = pl.seamPlusOfCircle z := by
    apply Subtype.ext
    rfl
  refine ⟨zz,?_⟩
  rw [pl.neckPoint_outer zz hOuter,hOriginal]
  rfl

/-- MAIN OPEN-COVER geometric result. The actual topological
original separating plumbing fibre is COVERED by:
  1. its surviving ORIGINAL positive core;
  2. its surviving ORIGINAL negative core;
  3. the true open two-sided holomorphic-coordinate neck.

All three sets are open in the same ORIGINAL quotient topology.
The old fixed-curve source can now inherit its holomorphic
curve charts away from the balanced seam and use the new
neck open partial homeomorphism across the seam. -/
theorem OriginalBalancedCutPlumbing.original_openCore_neck_cover :
    pl.plusCore ∪ pl.minusCore ∪
      Set.range pl.neckPoint = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  have hCuts := pl.originalCuts_cover
  have hInCuts : y ∈
      Set.range pl.inclPlus ∪ Set.range pl.inclMinus := by
    rw [hCuts]
    trivial
  by_cases hPlusCore : y ∈ pl.plusCore
  · exact Or.inl (Or.inl hPlusCore)
  · by_cases hMinusCore : y ∈ pl.minusCore
    · exact Or.inl (Or.inr hMinusCore)
    · have hp : y ∈ Set.range pl.inclPlus := by
        simpa only [OriginalBalancedCutPlumbing.minusCore,
          Set.mem_compl_iff, not_not] using hMinusCore
      have hm : y ∈ Set.range pl.inclMinus := by
        simpa only [OriginalBalancedCutPlumbing.plusCore,
          Set.mem_compl_iff, not_not] using hPlusCore
      have hSeam : y ∈ Set.range pl.gluedSeamMap := by
        rw [← pl.intersection_eq_physical_seam]
        exact ⟨hp,hm⟩
      exact Or.inr (pl.gluedSeam_range_subset_neck hSeam)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
