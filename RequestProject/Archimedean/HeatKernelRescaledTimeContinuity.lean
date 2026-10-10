module

public import RequestProject.Archimedean.HeatKernelRescaledSpatialContinuity
public import RequestProject.Archimedean.ChartHeatTimeBeta

/-! Fresh endpoint-controlled continuity of the genuine time convolution.
Time is rescaled to (0,1). The existing two-orientation mass/sup estimate,
after spatial integration, gives the integrable paired half-power bound.
There is no spacetime bound obtained by multiplying two singular suprema.
Fresh Lean validation is required. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

def heatRescaledSpatialTimeIntegrand (K L : ℝ → X → X → ℂ)
    (p : ℝ × X × X) (r : ℝ) : ℂ :=
  p.1 • spatialKernelCompose μ (K (p.1 - p.1 * r)) (L (p.1 * r)) p.2.1 p.2.2

theorem measureHeatConvolution_eq_rescaled
    (K L : ℝ → X → X → ℂ) {t : ℝ} (ht : 0 < t) (x y : X) :
    measureHeatConvolution μ K L t x y =
      ∫ r in Ioo (0 : ℝ) 1, heatRescaledSpatialTimeIntegrand μ K L (t, x, y) r := by
  let f : ℝ → ℂ := fun s => spatialKernelCompose μ (K (t - s)) (L s) x y
  have he := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f t
  have he' : t • (∫ r in Ioo (0 : ℝ) 1, f (t * r)) = ∫ s in Ioo 0 t, f s := by
    simpa only [mul_zero, mul_one, intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo] using he
  change (∫ s in Ioo 0 t, f s) = ∫ r in Ioo (0 : ℝ) 1, t • f (t * r)
  rw [integral_smul, he']

/-- The endpoint majorant comes from spatial mass/sup splitting before the
time variable is integrated. It is uniform on each positive-time strip. -/
theorem norm_heatRescaledSpatialTimeIntegrand_le
    {K L : ℝ → X → X → ℂ} {C D T δ : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hK : MeasureHeatKernelEnvelope μ K (heatResidualProfile C 0) T)
    (hL : MeasureHeatKernelEnvelope μ L (heatResidualProfile D 0) T)
    (hδ : 0 < δ) {p : ℝ × X × X} (hp : p ∈ heatPositiveTimeStrip δ T)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ‖heatRescaledSpatialTimeIntegrand μ K L p r‖ ≤
      (2 * C * D / δ) * ((Real.sqrt (1 - r))⁻¹ * (Real.sqrt r)⁻¹) := by
  have ht : 0 < p.1 := hδ.trans_le hp.1
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hs : p.1 * r ∈ Ioo 0 p.1 :=
    ⟨mul_pos ht hr.1, mul_lt_of_lt_one_right ht hr.2⟩
  have hb := norm_measureHeatSpatialTimeIntegrand_le μ hK hL ht hp.2 hs p.2.1 p.2.2
  simp only [heatResidualProfile, pow_zero, mul_one] at hb
  have hsqrt : Real.sqrt (p.1 - p.1 * r) * Real.sqrt (p.1 * r) =
      p.1 * (Real.sqrt (1 - r) * Real.sqrt r) := by
    rw [show p.1 - p.1 * r = p.1 * (1 - r) by ring,
      Real.sqrt_mul ht.le, Real.sqrt_mul ht.le]
    calc
      _ = (Real.sqrt p.1) ^ 2 * (Real.sqrt (1 - r) * Real.sqrt r) := by ring
      _ = _ := by rw [Real.sq_sqrt ht.le]
  calc
    _ = p.1 * ‖spatialKernelCompose μ (K (p.1 - p.1 * r)) (L (p.1 * r)) p.2.1 p.2.2‖ := by
      rw [heatRescaledSpatialTimeIntegrand, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    _ ≤ p.1 * ((2 / p.1) *
        ((C / Real.sqrt (p.1 - p.1 * r)) * (D / Real.sqrt (p.1 * r)))) :=
      mul_le_mul_of_nonneg_left hb ht.le
    _ = (2 * C * D / p.1) * ((Real.sqrt (1 - r))⁻¹ * (Real.sqrt r)⁻¹) := by
      rw [div_mul_div_comm, hsqrt]
      field_simp [ht.ne', (Real.sqrt_pos.mpr h1r).ne', (Real.sqrt_pos.mpr hr.1).ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) hδ hp.1) (by positivity)

variable [TopologicalSpace X] [FirstCountableTopology X]

/-- Actual joint strip continuity of the genuine spatial/time convolution. -/
theorem heatKernelStripContinuous_convolution
    {K L : ℝ → X → X → ℂ} {C D T : ℝ} {S : Set X}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hK : MeasureHeatKernelEnvelope μ K (heatResidualProfile C 0) T)
    (hL : MeasureHeatKernelEnvelope μ L (heatResidualProfile D 0) T)
    (hKc : HeatKernelStripContinuous K T) (hLc : HeatKernelStripContinuous L T)
    (hS : MeasurableSet S) (hfinite : μ S ≠ ⊤)
    (hsource : HeatKernelSourceSupport K T S) :
    HeatKernelStripContinuous (measureHeatConvolution μ K L) T := by
  intro δ hδ
  let F := heatRescaledSpatialTimeIntegrand μ K L
  let B : ℝ → ℝ := fun r =>
    (2 * C * D / δ) * ((Real.sqrt (1 - r))⁻¹ * (Real.sqrt r)⁻¹)
  have hBi : IntegrableOn B (Ioo (0 : ℝ) 1) :=
    (integrableOn_chartHeatTime_inv_sqrt_pair (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hm (p : ℝ × X × X) : AEStronglyMeasurable (F p) (volume.restrict (Ioo 0 1)) := by
    have hi := (measurable_measureHeatSpatialTimeIntegrand μ hK hL p.1).comp
      (show Measurable (fun r : ℝ => (p.1 * r, p.2.1, p.2.2)) from by fun_prop)
    exact (measurable_const.smul hi).aestronglyMeasurable
  have hc : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1),
      ContinuousOn (fun p => F p r) (heatPositiveTimeStrip δ T) := by
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro r hr
    have hs := continuousOn_heatRescaledSpatialCompose μ hC hD hK hL hKc hLc
      hS hfinite hsource hδ hr
    have hh := continuousOn_fst.smul hs
    simpa only [F, heatRescaledSpatialTimeIntegrand, mul_sub, mul_one] using hh
  have hi : ContinuousOn (fun p => ∫ r in Ioo (0 : ℝ) 1, F p r)
      (heatPositiveTimeStrip δ T) :=
    continuousOn_of_dominated (fun p _ => hm p)
      (fun p hp => ae_restrict_of_forall_mem measurableSet_Ioo
        (fun r hr => norm_heatRescaledSpatialTimeIntegrand_le μ hC hD hK hL hδ hp hr))
      hBi hc
  apply hi.congr
  intro p hp
  exact measureHeatConvolution_eq_rescaled μ K L (hδ.trans_le hp.1) p.2.1 p.2.2

end ArithCoh.Archimedean
