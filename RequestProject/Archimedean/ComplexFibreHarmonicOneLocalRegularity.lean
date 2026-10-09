module

public import RequestProject.Archimedean.ComplexFibreAdjointCutoffCancellation
public import RequestProject.Archimedean.ComplexFibreAdjointMetricRecovery
public import RequestProject.Archimedean.ComplexFibreIntegratedHarmonicOne
public import RequestProject.Archimedean.ComplexFibreLineL2SmoothReconstruction
public import RequestProject.Archimedean.ChartWeakDbarDivision

/-!
# Local smoothness of the actual harmonic one-form coordinates

The input is a vector in the original integrated adjoint graph with zero
adjoint derivative. Conjugated weak localization, the actual completed cutoff
cancellation, and the concrete scalar Weyl lemma produce a holomorphic metric
coefficient. Conjugation and division by the original positive smooth metric
recover local smooth representatives of the genuine finite form coordinates.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance harmonicOneLocalRegularityPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- For a genuinely harmonic adjoint graph vector, the local derivative is
exactly the completed cutoff error. -/
theorem complexFibreIntegratedAdjointGraph_harmonic_hasWeakDpartial
    (g : complexFibreIntegratedAdjointGraph C σ hSmooth L P A H)
    (hg : complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H g = 0)
    (i : P.frames) :
    ChartHasWeakDpartial
      (complexFibreFormL2MetricCutoff C σ hSmooth L P H i
        (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g))
      (complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i
        (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g)) := by
  have h := complexFibreIntegratedAdjointGraph_hasWeakDpartial C σ hSmooth L P A H i g
  have hd : complexFibreIntegratedAdjointLocalDerivative C σ hSmooth L P A H i g =
      complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i
        (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g) := by
    change _ - complexFibreAdjointScalarCutoff C σ hSmooth L P A H i
      (complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H g) = _
    rw [hg, map_zero, sub_zero]
    rfl
  rwa [hd] at h

/-- Reality of the partition weight turns the actual completed partial
cutoff identity into the literal dbar cancellation for conjugate L2 classes. -/
theorem complexFibreAdjointCutoffCancellation_conj_ae (i : P.frames)
    (η : ComplexFibreFormL2 C σ hSmooth L P H) :
    ∀ᵐ z ∂volume,
      complexFibrePartitionComplexWeightTest C σ hSmooth L P i z *
        chartL2Conj (complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i η) z =
      localDbar (complexFibrePartitionComplexWeightTest C σ hSmooth L P i) z *
        chartL2Conj (complexFibreFormL2MetricCutoff C σ hSmooth L P H i η) z := by
  filter_upwards [complexFibreAdjointCutoffCancellation_ae C σ hSmooth L P H i η,
    coeFn_chartL2Conj (complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i η),
    coeFn_chartL2Conj (complexFibreFormL2MetricCutoff C σ hSmooth L P H i η)]
    with z hz hE hU
  rw [hE, hU]
  have he := congrArg star hz
  rw [complexFibrePartitionComplexWeightTest_dpartial] at he
  simp only [star_mul, star_star] at he
  have hc : star (complexFibrePartitionComplexWeightTest C σ hSmooth L P i z) =
      complexFibrePartitionComplexWeightTest C σ hSmooth L P i z := by
    change star ((complexFibrePartitionChartWeight C σ hSmooth L P i z : ℝ) : ℂ) = _
    simp only [Complex.star_def, Complex.conj_ofReal]
    rfl
  rw [hc] at he
  simpa only [mul_comm] using he

/-- Every genuine harmonic adjoint graph vector has local smooth
representatives of its original finite form coordinates on positive chart
opens. No smoothness of the input completion is assumed. -/
theorem complexFibreIntegratedAdjointGraph_harmonic_coordinate_locally
    (g : complexFibreIntegratedAdjointGraph C σ hSmooth L P A H)
    (hg : complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H g = 0)
    (i : P.frames) {a : ℂ}
    (ha : a ∈ complexFibrePartitionPositiveTarget C σ hSmooth L P i) :
    ∃ r > 0, ball a r ⊆ complexFibrePartitionPositiveTarget C σ hSmooth L P i ∧
      ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
        (∀ᵐ z ∂volume, z ∈ ball a r → f z =
          complexFibreFormL2FiniteCoordinates C σ hSmooth L P H
            (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g) i z) := by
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
  obtain ⟨r, hr, hrU, F, hF, _, hFeq⟩ :=
    (hweak.on U).exists_analytic_quotient_ae_eq_nhds U.isOpen c.contDiff.contDiffOn hc
      hcancel ha
  let f : ℂ → ℂ := fun z => c z * star (F z) / (H.weight i.val z : ℂ)
  have hH : ContDiffOn ℝ ∞ (fun z => (H.weight i.val z : ℂ)) (ball a r) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((H.smooth i.val).mono (fun z hz => (hrU hz).1))
  have hHne (z : ℂ) (hz : z ∈ ball a r) : (H.weight i.val z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (H.positive i.val z (hrU hz).1).ne'
  have hf : ContDiffOn ℝ ∞ f (ball a r) := by
    simpa only [f, div_eq_mul_inv] using
      (c.contDiff.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hF)).contDiffOn.mul
        (hH.inv hHne)
  have hmetric : u =ᵐ[volume] fun z =>
      (complexFibrePartitionChartCompact C σ hSmooth L P i).indicator
        (fun z => (H.weight i.val z : ℂ)) z *
      complexFibreFormL2CoordinateProjection C σ hSmooth L P H i η z := by
    change complexFibreFormL2MetricCutoff C σ hSmooth L P H i η =ᵐ[volume] _
    rw [complexFibreFormL2MetricCutoff_eq_multiplier]
    exact coeFn_chartL2CompactMultiplier _ _ _ _ _
  have hfeq : ∀ᵐ z ∂volume, z ∈ ball a r → f z =
      complexFibreFormL2FiniteCoordinates C σ hSmooth L P H η i z := by
    filter_upwards [hFeq, coeFn_chartL2Conj u, hmetric] with z hz hconj hm
    intro hzB
    have hcz := hc z (hrU hzB)
    have hK : z ∈ complexFibrePartitionChartCompact C σ hSmooth L P i := by
      apply complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i
      apply subset_tsupport
      intro hzero
      apply hcz
      change (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) = 0
      rw [hzero, Complex.ofReal_zero]
    have hcstar : star (c z) = c z := by
      change star ((complexFibrePartitionChartWeight C σ hSmooth L P i z : ℝ) : ℂ) = _
      simp only [Complex.star_def, Complex.conj_ofReal]
      rfl
    change c z * star (F z) / (H.weight i.val z : ℂ) = _
    rw [hz hzB, hconj, star_div₀, star_star, hcstar, hm, indicator_of_mem hK]
    change c z * (((H.weight i.val z : ℂ) *
      complexFibreFormL2CoordinateProjection C σ hSmooth L P H i η z) / c z) /
        (H.weight i.val z : ℂ) =
      complexFibreFormL2CoordinateProjection C σ hSmooth L P H i η z
    field_simp [hcz, hHne z hzB]
  obtain ⟨s, hs, hsr, f', hf', _, hff'⟩ :=
    exists_smoothCompactSupport_eqOn_ball isOpen_ball (mem_ball_self hr) hf
  refine ⟨s, hs, hsr.trans hrU, f', hf', ?_⟩
  filter_upwards [hfeq] with z hz
  intro hzB
  exact (hff' hzB).trans (hz (hsr hzB))

/-- In particular the original harmonic-one space has locally smooth actual
form coordinates; the zero-derivative fact is its defining kernel property. -/
theorem complexFibreIntegratedHarmonicOne_coordinate_locally
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H)
    (i : P.frames) {a : ℂ}
    (ha : a ∈ complexFibrePartitionPositiveTarget C σ hSmooth L P i) :
    ∃ r > 0, ball a r ⊆ complexFibrePartitionPositiveTarget C σ hSmooth L P i ∧
      ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
        (∀ᵐ z ∂volume, z ∈ ball a r → f z =
          complexFibreFormL2FiniteCoordinates C σ hSmooth L P H
            (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g.val) i z) :=
  complexFibreIntegratedAdjointGraph_harmonic_coordinate_locally
    C σ hSmooth L P A H g.val g.property i ha

end ArithCoh.Archimedean
