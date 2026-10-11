module

public import RequestProject.Archimedean.ComplexFibreHarmonicMetricConjugateAnalytic
public import RequestProject.Archimedean.ChartSmoothRepresentativeGluing

/-!
# Analytic harmonic coefficients on whole positive partition charts

Local representatives of the actual normalized harmonic coefficient glue
because continuous functions which agree almost everywhere agree on every
open intersection. The existing smooth representative gluing theorem supplies
the global almost-everywhere statement; local equality with the harmonic
analytic representatives then proves analyticity.

The normalization is H * conj(q) / rho, with q the genuine completed
partition coordinate. Every equality and uniqueness assertion is restricted
to the actual positive partition target. No original global smooth form,
canonical-bundle identification, or Serre pairing is assumed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance harmonicMetricConjugateGluingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The measurable normalized coefficient of the actual harmonic vector.
The partition denominator removes the weight in the completed coordinate. -/
def complexFibreIntegratedHarmonicOne_normalizedMetricConjugate
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H)
    (i : P.frames) (z : ℂ) : ℂ :=
  (H.weight i.val z : ℂ) *
    conj (complexFibreFormL2CoordinateProjection C σ hSmooth L P H i
      (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g.val) z) /
    (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ)

/-- One analytic representative exists on each whole positive partition
target. Compatibility of the local choices is proved from their a.e. equality,
rather than supplied as a gluing premise. -/
theorem exists_complexFibreIntegratedHarmonicOne_analyticMetricConjugate
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H)
    (i : P.frames) :
    ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (complexFibrePartitionPositiveTarget C σ hSmooth L P i) ∧
      F =ᵐ[volume.restrict (complexFibrePartitionPositiveTarget C σ hSmooth L P i)]
        complexFibreIntegratedHarmonicOne_normalizedMetricConjugate C σ hSmooth L P A H g i := by
  let U := complexFibrePartitionPositiveTarget C σ hSmooth L P i
  let q := complexFibreIntegratedHarmonicOne_normalizedMetricConjugate C σ hSmooth L P A H g i
  have hloc : ∀ a ∈ (U : Set ℂ), ∃ V : Set ℂ, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      ∃ F : ℂ → ℂ, ContDiffOn ℝ ∞ F V ∧ F =ᵐ[volume.restrict V] q := by
    intro a ha
    obtain ⟨r, hr, hrU, F, hF, _, hFeq⟩ :=
      complexFibreIntegratedHarmonicOne_metricConjugate_locally
        C σ hSmooth L P A H g i ha
    exact ⟨ball a r, isOpen_ball, mem_ball_self hr, hrU, F, hF.contDiffOn,
      (ae_restrict_iff' isOpen_ball.measurableSet).mpr hFeq⟩
  obtain ⟨F, hFs, hFe⟩ := exists_contDiffOn_ae_eq_of_local U.isOpen hloc
  refine ⟨F, ?_, hFe⟩
  intro a ha
  obtain ⟨r, hr, hrU, G, hG, hGa, hGe⟩ :=
    complexFibreIntegratedHarmonicOne_metricConjugate_locally
      C σ hSmooth L P A H g i ha
  have hFeB : F =ᵐ[volume.restrict (ball a r)] q :=
    ae_restrict_of_ae_restrict_of_subset hrU hFe
  have hGeB : G =ᵐ[volume.restrict (ball a r)] q :=
    (ae_restrict_iff' isOpen_ball.measurableSet).mpr hGe
  have hFG : EqOn F G (ball a r) :=
    Measure.eqOn_open_of_ae_eq (hFeB.trans hGeB.symm) isOpen_ball
      (hFs.continuousOn.mono hrU) hG.continuous.continuousOn
  exact (hGa.congr isOpen_ball hFG.symm) a (mem_ball_self hr)

/-- Chosen analytic representative of the actual normalized coefficient.
Its values on the positive target are independent of this choice. -/
def complexFibreIntegratedHarmonicOne_analyticMetricConjugate
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H)
    (i : P.frames) : ℂ → ℂ :=
  Classical.choose
    (exists_complexFibreIntegratedHarmonicOne_analyticMetricConjugate C σ hSmooth L P A H g i)

theorem complexFibreIntegratedHarmonicOne_analyticMetricConjugate_analyticOnNhd
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H)
    (i : P.frames) :
    AnalyticOnNhd ℂ
      (complexFibreIntegratedHarmonicOne_analyticMetricConjugate C σ hSmooth L P A H g i)
      (complexFibrePartitionPositiveTarget C σ hSmooth L P i) :=
  (Classical.choose_spec
    (exists_complexFibreIntegratedHarmonicOne_analyticMetricConjugate
      C σ hSmooth L P A H g i)).1

theorem complexFibreIntegratedHarmonicOne_analyticMetricConjugate_ae_eq
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H)
    (i : P.frames) :
    complexFibreIntegratedHarmonicOne_analyticMetricConjugate C σ hSmooth L P A H g i
      =ᵐ[volume.restrict (complexFibrePartitionPositiveTarget C σ hSmooth L P i)]
        complexFibreIntegratedHarmonicOne_normalizedMetricConjugate C σ hSmooth L P A H g i :=
  (Classical.choose_spec
    (exists_complexFibreIntegratedHarmonicOne_analyticMetricConjugate
      C σ hSmooth L P A H g i)).2

/-- Full support of complex Lebesgue measure identifies every continuous
local representative with the chosen analytic coefficient on its open domain. -/
theorem complexFibreIntegratedHarmonicOne_analyticMetricConjugate_eqOn
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H)
    (i : P.frames) {V : Set ℂ} (hV : IsOpen V)
    (hVU : V ⊆ complexFibrePartitionPositiveTarget C σ hSmooth L P i)
    (F : ℂ → ℂ) (hF : ContinuousOn F V)
    (heq : F =ᵐ[volume.restrict V]
      complexFibreIntegratedHarmonicOne_normalizedMetricConjugate C σ hSmooth L P A H g i) :
    EqOn F
      (complexFibreIntegratedHarmonicOne_analyticMetricConjugate C σ hSmooth L P A H g i) V := by
  have hchosen :=
    ae_restrict_of_ae_restrict_of_subset hVU
      (complexFibreIntegratedHarmonicOne_analyticMetricConjugate_ae_eq C σ hSmooth L P A H g i)
  exact Measure.eqOn_open_of_ae_eq (heq.trans (Filter.EventuallyEq.symm hchosen)) hV hF
    ((complexFibreIntegratedHarmonicOne_analyticMetricConjugate_analyticOnNhd
      C σ hSmooth L P A H g i).continuousOn.mono hVU)

/-- Analytic representatives of the same normalized harmonic coefficient
are unique on the actual positive partition target. -/
theorem complexFibreIntegratedHarmonicOne_analyticMetricConjugate_unique
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H)
    (i : P.frames) (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (complexFibrePartitionPositiveTarget C σ hSmooth L P i))
    (heq : F =ᵐ[volume.restrict (complexFibrePartitionPositiveTarget C σ hSmooth L P i)]
      complexFibreIntegratedHarmonicOne_normalizedMetricConjugate C σ hSmooth L P A H g i) :
    EqOn F
      (complexFibreIntegratedHarmonicOne_analyticMetricConjugate C σ hSmooth L P A H g i)
      (complexFibrePartitionPositiveTarget C σ hSmooth L P i) :=
  complexFibreIntegratedHarmonicOne_analyticMetricConjugate_eqOn
    C σ hSmooth L P A H g i
    (complexFibrePartitionPositiveTarget C σ hSmooth L P i).isOpen
    (fun _ hz => hz) F hF.continuousOn heq

end ArithCoh.Archimedean

