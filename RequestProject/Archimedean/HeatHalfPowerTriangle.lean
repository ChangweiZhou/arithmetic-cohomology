module

public import RequestProject.Archimedean.HeatPositiveStrongTriangle
public import RequestProject.Archimedean.ChartHeatTimeBeta
public import RequestProject.Archimedean.HeatTimeTriangle

/-! The half-power Volterra majorant is jointly integrable on a finite
square. This follows from the actual scalar Beta integral in each row and
Bochner Fubini, and yields absolute integrability of operator compositions. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace ArithCoh.Archimedean

def heatHalfPowerTriangle (p : ℝ × ℝ) : ℝ :=
  if p.2 < p.1 then (Real.sqrt (p.1 - p.2))⁻¹ * (Real.sqrt p.2)⁻¹ else 0

theorem heatHalfPowerTriangle_nonneg (p : ℝ × ℝ) : 0 ≤ heatHalfPowerTriangle p := by
  unfold heatHalfPowerTriangle
  split_ifs <;> positivity

theorem measurable_heatHalfPowerTriangle : Measurable heatHalfPowerTriangle :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    (((measurable_fst.sub measurable_snd).sqrt.inv).mul measurable_snd.sqrt.inv)
    measurable_const

theorem integrable_heatHalfPowerTriangle_row {T r : ℝ} (hr : r ∈ Ioo 0 T) :
    Integrable (fun s => heatHalfPowerTriangle (r, s)) (volume.restrict (Ioo 0 T)) := by
  change Integrable ((Iio r).indicator
    (fun s => (Real.sqrt (r - s))⁻¹ * (Real.sqrt s)⁻¹)) (volume.restrict (Ioo 0 T))
  rw [integrable_indicator_iff measurableSet_Iio, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio]
  have hset : Iio r ∩ Ioo 0 T = Ioo 0 r := by
    ext s
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.1, h.2.trans hr.2⟩
  rw [hset]
  exact integrableOn_chartHeatTime_inv_sqrt_pair hr.1

theorem integral_norm_heatHalfPowerTriangle_row {T r : ℝ} (hr : r ∈ Ioo 0 T) :
    (∫ s in Ioo 0 T, ‖heatHalfPowerTriangle (r, s)‖) = Real.pi := by
  calc
    _ = ∫ s in Ioo 0 T, heatHalfPowerTriangle (r, s) :=
      integral_congr_ae (Eventually.of_forall (fun s =>
        Real.norm_of_nonneg (heatHalfPowerTriangle_nonneg (r, s))))
    _ = ∫ s in Ioo 0 r, (Real.sqrt (r - s))⁻¹ * (Real.sqrt s)⁻¹ :=
      heatTimeTriangle_row_eq (fun r s => (Real.sqrt (r - s))⁻¹ * (Real.sqrt s)⁻¹) T r hr
    _ = Real.pi := integral_chartHeatTime_inv_sqrt_pair hr.1

theorem integrable_heatHalfPowerTriangle (T : ℝ) :
    Integrable heatHalfPowerTriangle
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  apply (integrable_prod_iff measurable_heatHalfPowerTriangle.aestronglyMeasurable).mpr
  constructor
  · exact ae_restrict_of_forall_mem measurableSet_Ioo (fun r hr =>
      integrable_heatHalfPowerTriangle_row hr)
  · apply (integrable_const Real.pi).congr
    exact ae_restrict_of_forall_mem measurableSet_Ioo (fun r hr =>
      (integral_norm_heatHalfPowerTriangle_row hr).symm)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

variable (E : ℝ → X →L[ℂ] Y)
  (hE : ∀ w : X, ∀ t : ℝ, 0 < t → ContinuousAt (fun τ => E τ w) t)

include hE in
theorem positiveStrongAction_triangle_integrable
    (u : ℝ → X) {T B M : ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo 0 T)))
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hEnorm : ∀ τ ∈ Ioo 0 T, ‖E τ‖ ≤ B * (Real.sqrt τ)⁻¹)
    (hunorm : ∀ s ∈ Ioo 0 T, ‖u s‖ ≤ M * (Real.sqrt s)⁻¹) :
    Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then E (p.1 - p.2) (u p.2) else 0)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  apply ((integrable_heatHalfPowerTriangle T).const_mul (B * M)).mono'
    (positiveStrongAction_triangle_aestronglyMeasurable E hE u _ _ hu)
  have hr : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T)),
      p.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hs : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T)),
      p.2 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hr, hs] with p hpr hps
  by_cases hlt : p.2 < p.1
  · simp only [if_pos hlt, heatHalfPowerTriangle]
    have hd : p.1 - p.2 ∈ Ioo 0 T :=
      ⟨sub_pos.mpr hlt, (sub_lt_self _ hps.1).trans hpr.2⟩
    calc
      _ ≤ ‖E (p.1 - p.2)‖ * ‖u p.2‖ := (E (p.1 - p.2)).le_opNorm _
      _ ≤ (B * (Real.sqrt (p.1 - p.2))⁻¹) * (M * (Real.sqrt p.2)⁻¹) :=
        mul_le_mul (hEnorm _ hd) (hunorm _ hps) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · simp only [if_neg hlt, norm_zero, heatHalfPowerTriangle, mul_zero, le_refl]

end ArithCoh.Archimedean
