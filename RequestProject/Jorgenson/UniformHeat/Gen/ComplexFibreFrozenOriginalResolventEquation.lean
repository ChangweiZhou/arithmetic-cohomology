module

public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Archimedean.ComplexFibreFrozenOriginalResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity

/-! The actual residual forcing on the original integrated Hilbert space.
The literal R Phi C action is measurable and integrable and solves the true
original left resolvent equation. The transfer uses only the proved left
projection range and the exact synthesis-analysis reconstruction identity. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenOriginalResolventEquationPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance frozenOriginalResolventComplexSpace :
    NormedSpace ℂ (ComplexFibreLineL2 C σ hSmooth L P A H) := inferInstance
local instance frozenOriginalResolventRealSpace :
    NormedSpace ℝ (ComplexFibreLineL2 C σ hSmooth L P A H) := inferInstance

local notation "R" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
local notation "J" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
local notation "E₀" => complexFibreFrozenResidualOperatorTotal C σ hSmooth L P A H
local notation "E" => complexFibreFrozenResidualChartFamily C σ hSmooth L P A H
local notation "Φ" => complexFibreFrozenResidualResolvent C σ hSmooth L P A H ED
local notation "Ξ" => complexFibreFrozenOriginalResolvent C σ hSmooth L P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED
local notation "b" => ED.b

theorem complexFibreFrozenResidualChartFamily_received_resolvent
    (t : ℝ) {s : ℝ} (hs : 0 < s) (hsτ : s ≤ τ) (u : P.frames → ChartL2) :
    R (E t (Φ s u)) = E₀ t (R (Φ s u)) := by
  have hp := complexFibreFrozenChartProjection_resolvent C σ hSmooth L P A H ED hs hsτ u
  change J (R (Φ s u)) = Φ s u at hp
  calc
    _ = R (E t (J (R (Φ s u)))) := by rw [hp]
    _ = R (J (E₀ t (R (Φ s u)))) := by
      rw [complexFibreFrozenResidualChartFamily_coordinates]
    _ = _ := complexFibreFiniteChartSynthesis_coordinates C σ hSmooth L P A H _

theorem complexFibreFrozenOriginalResolvent_convolution_integrable
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ)
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    IntegrableOn (fun s => E₀ (t - s) (Ξ s f)) (Ioo 0 t) := by
  have hi := (complexFibreFiniteChartSynthesis C σ hSmooth L P A H).integrable_comp
    (complexFibreFrozenResidualResolvent_convolution_integrable C σ hSmooth L P A H ED ht htτ (J f))
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact complexFibreFrozenResidualChartFamily_received_resolvent C σ hSmooth L P A H ED
    (t - s) hs.1 (hs.2.le.trans htτ) (J f)

theorem complexFibreFrozenOriginalResolvent_triangle_integrable
    {T : ℝ} (hTτ : T ≤ τ)
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    Integrable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then E₀ (p.1 - p.2) (Ξ p.2 f) else 0)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  have hi := (complexFibreFiniteChartSynthesis C σ hSmooth L P A H).integrable_comp
    (complexFibreFrozenResidualResolvent_triangle_integrable C σ hSmooth L P A H ED hTτ (J f))
  have hs : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))),
      p.2 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  apply hi.congr
  filter_upwards [hs] with p hp
  change R (if p.2 < p.1 then E (p.1 - p.2) (Φ p.2 (J f)) else 0) =
    if p.2 < p.1 then E₀ (p.1 - p.2) (R (Φ p.2 (J f))) else 0
  by_cases hlt : p.2 < p.1
  · simp only [if_pos hlt]
    exact complexFibreFrozenResidualChartFamily_received_resolvent C σ hSmooth L P A H ED
      (p.1 - p.2) hp.1 (hp.2.le.trans hTτ) (J f)
  · simp only [if_neg hlt, map_zero]

theorem complexFibreFrozenOriginalResolvent_left_equation
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ)
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    Ξ t f = E₀ t f - ∫ s in Ioo 0 t, E₀ (t - s) (Ξ s f) := by
  have hi := complexFibreFrozenResidualResolvent_convolution_integrable C σ hSmooth L P A H ED ht htτ (J f)
  have hv := congrArg (fun u : P.frames → ChartL2 => R u)
    (complexFibreFrozenResidualResolvent_vector_equation C σ hSmooth L P A H ED ht htτ (J f))
  change R (Φ t (J f)) = R (E t (J f) - ∫ s in Ioo 0 t, E (t - s) (Φ s (J f))) at hv
  rw [map_sub, complexFibreFrozenResidualChartFamily_coordinates,
    complexFibreFiniteChartSynthesis_coordinates,
    ← (complexFibreFiniteChartSynthesis C σ hSmooth L P A H).integral_comp_comm hi] at hv
  refine hv.trans ?_
  apply congrArg (fun w => E₀ t f - w)
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change R (E (t - s) (Φ s (J f))) = E₀ (t - s) (R (Φ s (J f)))
  exact complexFibreFrozenResidualChartFamily_received_resolvent C σ hSmooth L P A H ED
    (t - s) hs.1 (hs.2.le.trans htτ) (J f)

end ArithCoh.Archimedean.UHG