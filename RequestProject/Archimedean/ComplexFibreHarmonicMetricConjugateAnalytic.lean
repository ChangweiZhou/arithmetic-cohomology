module

public import RequestProject.Archimedean.ComplexFibreMetricConjugateFormCoefficient
public import RequestProject.Archimedean.ComplexFibreHarmonicOneLocalRegularity

/-!
# Holomorphic metric-conjugate coefficients of actual harmonic one-forms

The original adjoint kernel supplies the weak partial equation. Conjugation,
the proved cutoff cancellation, and the scalar Weyl theorem give a holomorphic
representative of H * conj(q) / rho on each positive partition chart, where q
is the actual completed coordinate rho * a. For any original smooth form
representing the same completed vector, this is exactly H * conj(a), first
almost everywhere and then pointwise by continuity.

No perfect pairing or identification with omegaAdj is supplied or asserted.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance harmonicMetricConjugatePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The actual harmonic adjoint graph produces a holomorphic metric-conjugate
coefficient. Division removes the partition weight in the completed coordinate. -/
theorem complexFibreIntegratedAdjointGraph_harmonic_metricConjugate_locally
    (g : complexFibreIntegratedAdjointGraph C σ hSmooth L P A H)
    (hg : complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H g = 0)
    (i : P.frames) {a : ℂ}
    (ha : a ∈ complexFibrePartitionPositiveTarget C σ hSmooth L P i) :
    ∃ r > 0, ball a r ⊆ complexFibrePartitionPositiveTarget C σ hSmooth L P i ∧
      ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧ AnalyticOnNhd ℂ F (ball a r) ∧
        (∀ᵐ z ∂volume, z ∈ ball a r → F z =
          (H.weight i.val z : ℂ) *
            conj (complexFibreFormL2CoordinateProjection C σ hSmooth L P H i
              (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g) z) /
            (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ)) := by
  let η := complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g
  let U := complexFibrePartitionPositiveTarget C σ hSmooth L P i
  let c := complexFibrePartitionComplexWeightTest C σ hSmooth L P i
  let u := complexFibreFormL2MetricCutoff C σ hSmooth L P H i η
  let e := complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i η
  have hc (z : ℂ) (hz : z ∈ U) : c z ≠ 0 := by
    change (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) ≠ 0
    rw [complexFibrePartitionChartWeight_apply C σ hSmooth L P i hz.1]
    exact Complex.ofReal_ne_zero.mpr hz.2.ne'
  have hweak : ChartHasWeakDbar (chartL2Conj u) (chartL2Conj e) :=
    (complexFibreIntegratedAdjointGraph_harmonic_hasWeakDpartial
      C σ hSmooth L P A H g hg i).conj
  have hcancel : ∀ᵐ z ∂volume, z ∈ U →
      c z * chartL2Conj e z = localDbar c z * chartL2Conj u z := by
    filter_upwards [complexFibreAdjointCutoffCancellation_conj_ae C σ hSmooth L P H i η]
      with z hz
    exact fun _ => hz
  obtain ⟨r, hr, hrU, F, hF, hFa, hFeq⟩ :=
    (hweak.on U).exists_analytic_quotient_ae_eq_nhds U.isOpen c.contDiff.contDiffOn hc
      hcancel ha
  have hmetric : u =ᵐ[volume] fun z =>
      (complexFibrePartitionChartCompact C σ hSmooth L P i).indicator
        (fun z => (H.weight i.val z : ℂ)) z *
      complexFibreFormL2CoordinateProjection C σ hSmooth L P H i η z := by
    change complexFibreFormL2MetricCutoff C σ hSmooth L P H i η =ᵐ[volume] _
    rw [complexFibreFormL2MetricCutoff_eq_multiplier]
    exact coeFn_chartL2CompactMultiplier _ _ _ _ _
  refine ⟨r, hr, hrU, F, hF, hFa, ?_⟩
  filter_upwards [hFeq, coeFn_chartL2Conj u, hmetric] with z hz hconj hm
  intro hzB
  have hK : z ∈ complexFibrePartitionChartCompact C σ hSmooth L P i := by
    apply complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i
    apply subset_tsupport
    intro hzero
    apply hc z (hrU hzB)
    change (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) = 0
    rw [hzero, Complex.ofReal_zero]
  rw [hz hzB, hconj, hm, indicator_of_mem hK]
  change star ((H.weight i.val z : ℂ) *
      complexFibreFormL2CoordinateProjection C σ hSmooth L P H i η z) /
        (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) =
      (H.weight i.val z : ℂ) *
        conj (complexFibreFormL2CoordinateProjection C σ hSmooth L P H i η z) /
        (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ)
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]

/-- The zero-derivative premise is the defining property of the original
harmonic-one space; no extra PDE hypothesis is needed. -/
theorem complexFibreIntegratedHarmonicOne_metricConjugate_locally
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H)
    (i : P.frames) {a : ℂ}
    (ha : a ∈ complexFibrePartitionPositiveTarget C σ hSmooth L P i) :
    ∃ r > 0, ball a r ⊆ complexFibrePartitionPositiveTarget C σ hSmooth L P i ∧
      ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧ AnalyticOnNhd ℂ F (ball a r) ∧
        (∀ᵐ z ∂volume, z ∈ ball a r → F z =
          (H.weight i.val z : ℂ) *
            conj (complexFibreFormL2CoordinateProjection C σ hSmooth L P H i
              (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g.val) z) /
            (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ)) :=
  complexFibreIntegratedAdjointGraph_harmonic_metricConjugate_locally
    C σ hSmooth L P A H g.val g.property i ha

/-- The literal metric-conjugate coefficient is continuous on its original
chart target, so almost-everywhere analytic representatives determine it. -/
theorem complexFibreMetricConjugateFormCoefficient_continuousOn
    (form : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    ContinuousOn (complexFibreMetricConjugateFormCoefficient C σ hSmooth L H form i)
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  classical
  obtain ⟨hf, hfeq⟩ := complexFibreLine01CoefficientRepresentative_spec C σ hSmooth L
    (complexFibreOpenLineOneTopEquiv C σ hSmooth L form) i
  have hq : ContinuousOn (complexFibreOriginalFormCoefficient C σ hSmooth L form i)
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
    apply hf.continuousOn.congr
    intro z hz
    rw [complexFibreOriginalFormCoefficient, dif_pos hz]
    exact (hfeq ⟨z, hz⟩).symm
  exact (Complex.continuous_ofReal.comp_continuousOn (H.smooth i).continuousOn).mul hq.star

/-- Every original smooth representative of an actual harmonic-one vector has
a holomorphic H_i * conj(a_i) on each positive partition chart. -/
theorem complexFibreIntegratedHarmonicOne_smooth_metricConjugate_analyticOnNhd
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H)
    (form : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (hform : complexFibreSmoothFormToL2 C σ hSmooth L P H form =
      complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g.val)
    (i : P.frames) :
    AnalyticOnNhd ℂ (complexFibreMetricConjugateFormCoefficient C σ hSmooth L H form i.val)
      (complexFibrePartitionPositiveTarget C σ hSmooth L P i) := by
  intro a ha
  obtain ⟨r, hr, hrU, F, hF, hFa, hFeq⟩ :=
    complexFibreIntegratedHarmonicOne_metricConjugate_locally
      C σ hSmooth L P A H g i ha
  have hcoord := complexFibreFormL2CoordinateProjection_ofSmooth_ae C σ hSmooth L P H i form
  rw [hform] at hcoord
  have hae : F =ᵐ[volume.restrict (ball a r)]
      complexFibreMetricConjugateFormCoefficient C σ hSmooth L H form i.val := by
    apply (ae_restrict_iff' isOpen_ball.measurableSet).mpr
    filter_upwards [hFeq, hcoord] with z hz hq
    intro hzB
    have hc : (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) ≠ 0 := by
      rw [complexFibrePartitionChartWeight_apply C σ hSmooth L P i (hrU hzB).1]
      exact Complex.ofReal_ne_zero.mpr (hrU hzB).2.ne'
    rw [hz hzB, hq]
    simp only [complexFibreMetricConjugateFormCoefficient, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
    field_simp [hc] <;> ring
  have hcont := (complexFibreMetricConjugateFormCoefficient_continuousOn
    C σ hSmooth L H form i.val).mono (fun z hz => (hrU hz).1)
  have heq := Measure.eqOn_open_of_ae_eq hae isOpen_ball hF.continuous.continuousOn hcont
  exact (hFa.congr isOpen_ball heq) a (mem_ball_self hr)

end ArithCoh.Archimedean

