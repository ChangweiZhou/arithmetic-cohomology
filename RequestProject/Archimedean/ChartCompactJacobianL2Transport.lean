module

public import RequestProject.Archimedean.ComplexFibreChartJacobian
public import RequestProject.Archimedean.L2DominatedMeasurePullback
public import RequestProject.Archimedean.L2WeightedMeasureMultiplier

/-!
# Literal compact holomorphic overlap transport on actual L2 classes

The intermediate measure is the actual complex Jacobian on the compact
source set. Change of variables identifies its pushforward with restricted
Lebesgue measure. A coefficient bounded relative to this Jacobian then gives
ordinary L2 transport, including a literal a.e. formula and zero extension.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace ArithCoh.Archimedean

variable (T : OpenPartialHomeomorph ℂ ℂ) (S : Set ℂ)

/-- The actual Jacobian density, extended by zero off the compact set. -/
def chartCompactJacobianDensity : ℂ → ℝ≥0 :=
  S.indicator (fun z => Real.toNNReal (Complex.normSq (deriv T z)))

/-- The full-plane measure used for literal pullback. -/
def chartCompactJacobianMeasure : Measure ℂ :=
  volume.withDensity (fun z => (chartCompactJacobianDensity T S z : ℝ≥0∞))

theorem chartCompactJacobianDensity_measurable
    (hS : IsCompact S) (hsub : S ⊆ T.source)
    (hT : AnalyticOnNhd ℂ T T.source) :
    Measurable (chartCompactJacobianDensity T S) := by
  classical
  have hd : ContinuousOn (fun z => Real.toNNReal (Complex.normSq (deriv T z))) S :=
    continuous_real_toNNReal.comp_continuousOn
      (Complex.continuous_normSq.comp_continuousOn (hT.deriv.continuousOn.mono hsub))
  exact hd.measurable_piecewise continuousOn_const hS.isClosed.measurableSet

theorem chartCompactJacobianMeasure_eq_restrict (hS : IsCompact S) :
    chartCompactJacobianMeasure T S =
      (volume.restrict S).withDensity
        (fun z => ENNReal.ofReal (Complex.normSq (deriv T z))) := by
  classical
  rw [chartCompactJacobianMeasure, ← withDensity_indicator hS.isClosed.measurableSet]
  congr 1
  funext z
  by_cases hz : z ∈ S
  · simp only [chartCompactJacobianDensity, indicator_of_mem hz,
      ENNReal.ofNNReal_toNNReal]
  · simp only [chartCompactJacobianDensity, indicator_of_notMem hz, ENNReal.coe_zero]

theorem chartCompactJacobianTransition_aemeasurable
    (hS : IsCompact S) (hsub : S ⊆ T.source) :
    AEMeasurable T (chartCompactJacobianMeasure T S) := by
  rw [chartCompactJacobianMeasure_eq_restrict T S hS]
  exact ((T.continuousOn.mono hsub).aemeasurable hS.isClosed.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- Exact measure-level change of variables for the genuine holomorphic map. -/
theorem chartCompactJacobianMeasure_map
    (hS : IsCompact S) (hsub : S ⊆ T.source)
    (hT : AnalyticOnNhd ℂ T T.source) :
    Measure.map T (chartCompactJacobianMeasure T S) = volume.restrict (T '' S) := by
  rw [chartCompactJacobianMeasure_eq_restrict T S hS]
  have hd : ∀ z ∈ S, HasFDerivWithinAt T (deriv T z • (1 : ℂ →L[ℝ] ℂ)) S z :=
    fun z hz => (hT z (hsub hz)).differentiableAt.hasDerivAt.complexToReal_fderiv.hasFDerivWithinAt
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure ℂ)
    hS.isClosed.measurableSet.nullMeasurableSet hd (T.injOn.mono hsub)
  simpa only [complexScalar_real_det, abs_of_nonneg (Complex.normSq_nonneg _)] using h

theorem chartCompactJacobianMeasure_map_le
    (hS : IsCompact S) (hsub : S ⊆ T.source)
    (hT : AnalyticOnNhd ℂ T T.source) :
    Measure.map T (chartCompactJacobianMeasure T S) ≤ volume := by
  rw [chartCompactJacobianMeasure_map T S hS hsub hT]
  exact Measure.restrict_le_self

/-- The actual Jacobian-weighted contraction, before multiplication. -/
def chartCompactJacobianPullback
    (hS : IsCompact S) (hsub : S ⊆ T.source)
    (hT : AnalyticOnNhd ℂ T T.source) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (chartCompactJacobianMeasure T S) :=
  l2DominatedPullbackCLM (chartCompactJacobianMeasure T S) volume T
    (chartCompactJacobianTransition_aemeasurable T S hS hsub)
    (chartCompactJacobianMeasure_map_le T S hS hsub hT)

theorem chartCompactJacobianPullback_ae
    (hS : IsCompact S) (hsub : S ⊆ T.source)
    (hT : AnalyticOnNhd ℂ T T.source) (q : Lp ℂ 2 (volume : Measure ℂ)) :
    chartCompactJacobianPullback T S hS hsub hT q =ᵐ[chartCompactJacobianMeasure T S]
      q ∘ T :=
  l2DominatedPullbackCLM_ae (chartCompactJacobianMeasure T S) volume T
    (chartCompactJacobianTransition_aemeasurable T S hS hsub)
    (chartCompactJacobianMeasure_map_le T S hS hsub hT) q

variable (m : ℂ → ℂ)

theorem chartCompactTransportCoefficient_measurable (hS : IsCompact S)
    (hm : ContinuousOn m S) : Measurable (S.indicator m) := by
  classical
  exact hm.measurable_piecewise continuousOn_const hS.isClosed.measurableSet

theorem chartCompactTransportCoefficient_bound (B : ℝ)
    (hb : ∀ z ∈ S, ‖m z‖ ^ 2 ≤ B * Complex.normSq (deriv T z)) :
    ∀ z, ‖S.indicator m z‖ ^ 2 ≤ B * (chartCompactJacobianDensity T S z : ℝ) := by
  classical
  intro z
  by_cases hz : z ∈ S
  · simpa only [chartCompactJacobianDensity, indicator_of_mem hz,
      Real.coe_toNNReal _ (Complex.normSq_nonneg _)] using hb z hz
  · simp only [chartCompactJacobianDensity, indicator_of_notMem hz,
      norm_zero, zero_pow (by decide : 2 ≠ 0), NNReal.coe_zero, mul_zero, le_refl]

/-- The literal compact-overlap operator. Its Jacobian bound is a proved
input at each geometric specialization, not a conclusion supplied as a field. -/
def chartCompactJacobianL2Transport
    (hS : IsCompact S) (hsub : S ⊆ T.source)
    (hT : AnalyticOnNhd ℂ T T.source) (hm : ContinuousOn m S)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ z ∈ S, ‖m z‖ ^ 2 ≤ B * Complex.normSq (deriv T z)) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  (weightedL2MulCLM volume (chartCompactJacobianDensity T S)
    (chartCompactJacobianDensity_measurable T S hS hsub hT) (S.indicator m)
    (chartCompactTransportCoefficient_measurable S m hS hm) B hB
    (chartCompactTransportCoefficient_bound T S m B hb)).comp
      (chartCompactJacobianPullback T S hS hsub hT)

/-- Ordinary-volume a.e. formula for any representative of the input class.
The zero-density locus is handled by the accepted weighted multiplier. -/
theorem chartCompactJacobianL2Transport_ae_of_ae
    (hS : IsCompact S) (hsub : S ⊆ T.source)
    (hT : AnalyticOnNhd ℂ T T.source) (hm : ContinuousOn m S)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ z ∈ S, ‖m z‖ ^ 2 ≤ B * Complex.normSq (deriv T z))
    (q : Lp ℂ 2 (volume : Measure ℂ)) (g : ℂ → ℂ) (hq : q =ᵐ[volume] g) :
    chartCompactJacobianL2Transport T S m hS hsub hT hm B hB hb q =ᵐ[volume]
      fun z => S.indicator m z * g (T z) := by
  have hin : chartCompactJacobianPullback T S hS hsub hT q
      =ᵐ[chartCompactJacobianMeasure T S] g ∘ T :=
    (chartCompactJacobianPullback_ae T S hS hsub hT q).trans
      (ae_of_ae_map (chartCompactJacobianTransition_aemeasurable T S hS hsub)
        (ae_mono (chartCompactJacobianMeasure_map_le T S hS hsub hT) hq))
  exact (weightedL2MulCLM_ae volume (chartCompactJacobianDensity T S)
    (chartCompactJacobianDensity_measurable T S hS hsub hT) (S.indicator m)
    (chartCompactTransportCoefficient_measurable S m hS hm) B hB
    (chartCompactTransportCoefficient_bound T S m B hb)
    (chartCompactJacobianPullback T S hS hsub hT q)).trans
      (weightedL2Mul_congr_ae volume (chartCompactJacobianDensity T S)
        (chartCompactJacobianDensity_measurable T S hS hsub hT) (S.indicator m) B
        (chartCompactTransportCoefficient_bound T S m B hb) hin)

theorem chartCompactJacobianL2Transport_ae
    (hS : IsCompact S) (hsub : S ⊆ T.source)
    (hT : AnalyticOnNhd ℂ T T.source) (hm : ContinuousOn m S)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ z ∈ S, ‖m z‖ ^ 2 ≤ B * Complex.normSq (deriv T z))
    (q : Lp ℂ 2 (volume : Measure ℂ)) :
    chartCompactJacobianL2Transport T S m hS hsub hT hm B hB hb q =ᵐ[volume]
      fun z => S.indicator m z * q (T z) :=
  chartCompactJacobianL2Transport_ae_of_ae T S m hS hsub hT hm B hB hb q q
    (Eventually.of_forall (fun _ => rfl))

theorem chartCompactJacobianL2Transport_support
    (hS : IsCompact S) (hsub : S ⊆ T.source)
    (hT : AnalyticOnNhd ℂ T T.source) (hm : ContinuousOn m S)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ z ∈ S, ‖m z‖ ^ 2 ≤ B * Complex.normSq (deriv T z))
    (q : Lp ℂ 2 (volume : Measure ℂ)) :
    ∀ᵐ z ∂volume, z ∉ S → chartCompactJacobianL2Transport T S m hS hsub hT hm B hB hb q z = 0 := by
  classical
  filter_upwards [chartCompactJacobianL2Transport_ae T S m hS hsub hT hm B hB hb q]
    with z hz
  intro hzero
  rw [hz, indicator_of_notMem hzero, zero_mul]

end ArithCoh.Archimedean
