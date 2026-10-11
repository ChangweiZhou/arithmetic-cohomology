module

public import RequestProject.Archimedean.ComplexFibreFormL2SmoothReconstruction
public import RequestProject.Archimedean.ComplexFibreHarmonicMetricConjugateAnalytic

/-!
# Original global smooth representatives of actual harmonic one-forms

The proved local harmonic regularity and completed one-form reconstruction
produce a global section of the original smooth (0,1)-form sheaf with exactly
the given integrated L2 image. Injectivity of that original inclusion gives
uniqueness and complex linearity. Its literal metric-conjugate coefficient is
holomorphic on every positive partition chart without a supplied smooth
representative or Serre equivalence.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance harmonicOneSmoothRepresentativePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- Every actual harmonic-one vector is the L2 image of an original global
smooth one-form. The local regularity premise is proved from its kernel property. -/
theorem exists_complexFibreIntegratedHarmonicOne_smoothRepresentative
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H) :
    ∃ s : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤,
      complexFibreSmoothFormToL2 C σ hSmooth L P H s =
        complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g.val := by
  apply complexFibreFormL2_exists_smooth_of_locally_smooth_coordinates C σ hSmooth L P H
  intro i z hz
  obtain ⟨r, hr, hrU, f, hf, heq⟩ :=
    complexFibreIntegratedHarmonicOne_coordinate_locally C σ hSmooth L P A H g i hz
  exact ⟨ball z r, isOpen_ball, mem_ball_self hr, hrU, f, hf.contDiffOn,
    (ae_restrict_iff' isOpen_ball.measurableSet).mpr heq⟩

/-- The unique original smooth form representing the harmonic vector. -/
def complexFibreIntegratedHarmonicOne_smoothRepresentative
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H) :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ :=
  Classical.choose
    (exists_complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H g)

theorem complexFibreIntegratedHarmonicOne_smoothRepresentative_toL2
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H) :
    complexFibreSmoothFormToL2 C σ hSmooth L P H
      (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H g) =
        complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g.val :=
  Classical.choose_spec
    (exists_complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H g)

theorem complexFibreIntegratedHarmonicOne_smoothRepresentative_unique
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H)
    (s : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (hs : complexFibreSmoothFormToL2 C σ hSmooth L P H s =
      complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g.val) :
    s = complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H g :=
  (complexFibreSmoothFormToL2_injective C σ hSmooth L P H)
    (hs.trans (complexFibreIntegratedHarmonicOne_smoothRepresentative_toL2
      C σ hSmooth L P A H g).symm)

/-- The actual smooth reconstruction is complex-linear, as follows from
its exact L2 image and injectivity of the original smooth inclusion. -/
def complexFibreIntegratedHarmonicOne_smoothRepresentativeLinear :
    ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H →ₗ[ℂ]
      complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ where
  toFun := complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H
  map_add' := by
    intro g h
    apply complexFibreSmoothFormToL2_injective C σ hSmooth L P H
    rw [map_add, complexFibreIntegratedHarmonicOne_smoothRepresentative_toL2,
      complexFibreIntegratedHarmonicOne_smoothRepresentative_toL2,
      complexFibreIntegratedHarmonicOne_smoothRepresentative_toL2]
    exact map_add (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H) g.val h.val
  map_smul' := by
    intro a g
    apply complexFibreSmoothFormToL2_injective C σ hSmooth L P H
    rw [map_smul, complexFibreIntegratedHarmonicOne_smoothRepresentative_toL2,
      complexFibreIntegratedHarmonicOne_smoothRepresentative_toL2]
    exact map_smul (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H) a g.val

/-- The metric-conjugate coefficient of the constructed original global
smooth form is holomorphic on each actual positive partition target. -/
theorem complexFibreIntegratedHarmonicOne_smoothRepresentative_metricConjugate_analyticOnNhd
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H) (i : P.frames) :
    AnalyticOnNhd ℂ
      (complexFibreMetricConjugateFormCoefficient C σ hSmooth L H
        (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H g) i.val)
      (complexFibrePartitionPositiveTarget C σ hSmooth L P i) :=
  complexFibreIntegratedHarmonicOne_smooth_metricConjugate_analyticOnNhd
    C σ hSmooth L P A H g _
    (complexFibreIntegratedHarmonicOne_smoothRepresentative_toL2 C σ hSmooth L P A H g) i

end ArithCoh.Archimedean

