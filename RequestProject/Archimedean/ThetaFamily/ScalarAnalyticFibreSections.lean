import RequestProject.Archimedean.ThetaFamily.ScalarAnalyticFibreLocalFrames
import RequestProject.Archimedean.ThetaFamily.AbelMapHolomorphic

/-!
# Analytic scalar germs for the actual two-frame section receiver

Analytic order is explicitly `ω`. The scalar predicate uses local ambient
representatives on an already given complex charted space. Its algebra rules
supply direct frame-coordinate trivializations of the actual dependent-section
sheaves. The final specialization keeps the original curve atlas and the open
parameter disk, with the displayed slice `x ↦ (x, ⟨q, hq⟩)`.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory TopologicalSpace Opposite Set
open scoped ContDiff Manifold Topology

namespace ArithCoh.Archimedean.ThetaFamily.ScalarAnalyticFibreSections

open TwoFrameFibreSectionSheaf

section OriginalCurve

open AlgebraicGeometry NumberField ArithCoh.Curves

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance originalCurveTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Only the physical product with the open parameter disk is used. -/
abbrev originalCurveProduct (r : ℝ) : TopCat.{0} :=
  TopCat.of (ComplexRationalPoint C σ × parameterDisk r)

/-- The inherited physical product is an analytic complex manifold. -/
theorem originalCurveProduct_isManifold (r : ℝ) :
    letI := complexFibreChartedSpace C σ hSmooth
    IsManifold ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ))) ω (originalCurveProduct C σ r) := by
  letI := complexFibreChartedSpace C σ hSmooth
  letI := abelCurve_complexManifold C σ hSmooth
  infer_instance

/-- The explicit fixed-parameter slice lands in the disk using its actual bound. -/
def originalCurveSlice (r : ℝ) (q : ℂ) (hq : ‖q‖ < r / 4) :
    ComplexRationalPoint C σ → originalCurveProduct C σ r :=
  fun x => (x, ⟨q, hq⟩)

theorem originalCurveSlice_contMDiff (r : ℝ) (q : ℂ) (hq : ‖q‖ < r / 4) :
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiff (𝓘(ℂ, ℂ)) ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ))) ω
      (originalCurveSlice C σ r q hq) := by
  letI := complexFibreChartedSpace C σ hSmooth
  exact contMDiff_id.prodMk contMDiff_const

/-- Analytic germs on the actual product restrict to analytic germs on the
original curve through the displayed fixed-parameter slice. -/
theorem originalCurveSlice_preserves (r : ℝ) (q : ℂ) (hq : ‖q‖ < r / 4) :
    letI := complexFibreChartedSpace C σ hSmooth
    ScalarPullbackPreserves (B := originalCurveProduct C σ r)
      (Y := TopCat.of (ComplexRationalPoint C σ)) (originalCurveSlice C σ r q hq)
      (originalCurveSlice_contMDiff C σ hSmooth r q hq).continuous
      (analyticGerms (M := originalCurveProduct C σ r)
        ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ))))
      (analyticGerms (M := ComplexRationalPoint C σ) (𝓘(ℂ, ℂ))) := by
  letI := complexFibreChartedSpace C σ hSmooth
  exact analyticGerms_pullback ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ))) (𝓘(ℂ, ℂ))
    (originalCurveSlice C σ r q hq) (originalCurveSlice_contMDiff C σ hSmooth r q hq)

/-- Restricting the constructed section comparison along the actual analytic
slice agrees with comparing the two independently restricted section families. -/
theorem originalCurveSlice_parameter_square (r : ℝ) (q : ℂ) (hq : ‖q‖ < r / 4)
    {F G : originalCurveProduct C σ r → ModuleCat.{0} ℂ} (d : Data F G)
    (V : Opens (originalCurveProduct C σ r))
    (s : letI := complexFibreChartedSpace C σ hSmooth
      Sections F d.opens d.familyCoord
      (analyticGerms (M := originalCurveProduct C σ r)
        ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ)))) V) :
    letI := complexFibreChartedSpace C σ hSmooth
    restrictParameter (B := originalCurveProduct C σ r)
      (Y := TopCat.of (ComplexRationalPoint C σ)) (originalCurveSlice C σ r q hq)
      (originalCurveSlice_contMDiff C σ hSmooth r q hq).continuous
      G d.opens d.originalCoord
      (analyticGerms (M := originalCurveProduct C σ r)
        ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ))))
      (analyticGerms (M := ComplexRationalPoint C σ) (𝓘(ℂ, ℂ)))
      (originalCurveSlice_preserves C σ hSmooth r q hq) V
      (sectionEquiv (B := originalCurveProduct C σ r) d
        (analyticGerms (M := originalCurveProduct C σ r)
          ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ)))) V s) =
    sectionEquiv (B := TopCat.of (ComplexRationalPoint C σ))
      (Data.pullback (B := originalCurveProduct C σ r)
        (Y := TopCat.of (ComplexRationalPoint C σ)) (originalCurveSlice C σ r q hq)
      (originalCurveSlice_contMDiff C σ hSmooth r q hq).continuous d)
      (analyticGerms (M := ComplexRationalPoint C σ) (𝓘(ℂ, ℂ)))
      (preimageOpen (B := originalCurveProduct C σ r)
        (Y := TopCat.of (ComplexRationalPoint C σ)) (originalCurveSlice C σ r q hq)
        (originalCurveSlice_contMDiff C σ hSmooth r q hq).continuous V)
      (restrictParameter (B := originalCurveProduct C σ r)
      (Y := TopCat.of (ComplexRationalPoint C σ)) (originalCurveSlice C σ r q hq)
        (originalCurveSlice_contMDiff C σ hSmooth r q hq).continuous
        F d.opens d.familyCoord
        (analyticGerms (M := originalCurveProduct C σ r)
          ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ))))
        (analyticGerms (M := ComplexRationalPoint C σ) (𝓘(ℂ, ℂ)))
        (originalCurveSlice_preserves C σ hSmooth r q hq) V s) := by
  letI := complexFibreChartedSpace C σ hSmooth
  apply Subtype.ext
  funext x
  rfl

/-- The actual parameter evaluation square uses the analytic slice premise
proved above, and evaluates in the unchanged original fibre. -/
theorem originalCurveSlice_parameter_evaluate (r : ℝ) (q : ℂ) (hq : ‖q‖ < r / 4)
    {F G : originalCurveProduct C σ r → ModuleCat.{0} ℂ} (d : Data F G)
    (V : Opens (originalCurveProduct C σ r))
    (s : letI := complexFibreChartedSpace C σ hSmooth
      Sections F d.opens d.familyCoord
      (analyticGerms (M := originalCurveProduct C σ r)
        ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ)))) V)
    (x : letI := complexFibreChartedSpace C σ hSmooth
      preimageOpen (B := originalCurveProduct C σ r)
        (Y := TopCat.of (ComplexRationalPoint C σ)) (originalCurveSlice C σ r q hq)
      (originalCurveSlice_contMDiff C σ hSmooth r q hq).continuous V) :
    letI := complexFibreChartedSpace C σ hSmooth
    (restrictParameter (B := originalCurveProduct C σ r)
      (Y := TopCat.of (ComplexRationalPoint C σ)) (originalCurveSlice C σ r q hq)
      (originalCurveSlice_contMDiff C σ hSmooth r q hq).continuous
      G d.opens d.originalCoord
      (analyticGerms (M := originalCurveProduct C σ r)
        ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ))))
      (analyticGerms (M := ComplexRationalPoint C σ) (𝓘(ℂ, ℂ)))
      (originalCurveSlice_preserves C σ hSmooth r q hq) V
      (sectionEquiv (B := originalCurveProduct C σ r) d
        (analyticGerms (M := originalCurveProduct C σ r)
          ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ)))) V s)).val x =
        fibreEquiv d (originalCurveSlice C σ r q hq x.val)
          (s.val ⟨originalCurveSlice C σ r q hq x.val, x.property⟩) := by
  letI := complexFibreChartedSpace C σ hSmooth
  rfl

end OriginalCurve

end ArithCoh.Archimedean.ThetaFamily.ScalarAnalyticFibreSections
