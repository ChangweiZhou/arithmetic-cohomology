module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! New reconstruction, 2026-10-09; requires fresh Lean validation.
The time triangle is the literal measurable subset `0 < s < r < t` of a
finite square. Its row integrability and exchange of integration order
follow from Bochner Fubini, and elapsed time is translated by Lebesgue
invariance. No convolution identity is assumed. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory

namespace ArithCoh.Archimedean

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

theorem heatTimeTriangle_row_eq (F : ℝ → ℝ → Z) (t r : ℝ) (hr : r ∈ Ioo 0 t) :
    (∫ s in Ioo 0 t, if s < r then F r s else 0) = ∫ s in Ioo 0 r, F r s := by
  classical
  change (∫ s, (Iio r).indicator (F r) s ∂volume.restrict (Ioo 0 t)) = _
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hset : Iio r ∩ Ioo 0 t = Ioo 0 r := by
    ext s
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.1, h.2.trans hr.2⟩
  rw [hset]

theorem heatTimeTriangle_column_eq (F : ℝ → ℝ → Z) (t s : ℝ) (hs : s ∈ Ioo 0 t) :
    (∫ r in Ioo 0 t, if s < r then F r s else 0) = ∫ r in Ioo s t, F r s := by
  classical
  change (∫ r, (Ioi s).indicator (fun r => F r s) r ∂volume.restrict (Ioo 0 t)) = _
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hset : Ioi s ∩ Ioo 0 t = Ioo s t := by
    ext r
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, hs.1.trans h.1, h.2⟩
  rw [hset]

theorem heatTimeTriangle_integrable_rows (F : ℝ → ℝ → Z) (t : ℝ)
    (hF : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then F p.1 p.2 else 0)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t)))) :
    IntegrableOn (fun r => ∫ s in Ioo 0 r, F r s) (Ioo 0 t) := by
  apply hF.integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact heatTimeTriangle_row_eq F t r hr

theorem heatTimeTriangle_integrable_columns (F : ℝ → ℝ → Z) (t : ℝ)
    (hF : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then F p.1 p.2 else 0)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t)))) :
    IntegrableOn (fun s => ∫ r in Ioo s t, F r s) (Ioo 0 t) := by
  apply hF.integral_prod_right.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact heatTimeTriangle_column_eq F t s hs

theorem heatTimeTriangle_integral_swap (F : ℝ → ℝ → Z) (t : ℝ)
    (hF : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then F p.1 p.2 else 0)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t)))) :
    (∫ s in Ioo 0 t, ∫ r in Ioo s t, F r s) =
      ∫ r in Ioo 0 t, ∫ s in Ioo 0 r, F r s := by
  calc
    _ = ∫ s in Ioo 0 t, ∫ r in Ioo 0 t, if s < r then F r s else 0 := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      exact (heatTimeTriangle_column_eq F t s hs).symm
    _ = ∫ r in Ioo 0 t, ∫ s in Ioo 0 t, if s < r then F r s else 0 :=
      (integral_integral_swap hF).symm
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      exact heatTimeTriangle_row_eq F t r hr

theorem heatTimeTriangle_elapsed (f : ℝ → Z) {s t : ℝ} (hst : s ≤ t) :
    (∫ a in Ioo 0 (t - s), f a) = ∫ r in Ioo s t, f (r - s) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (sub_nonneg.mpr hst),
    ← intervalIntegral.integral_of_le hst]
  simpa only [add_sub_cancel_right, zero_add, sub_add_cancel] using
    (intervalIntegral.integral_comp_add_right (fun r => f (r - s))
      (a := 0) (b := t - s) s)

end ArithCoh.Archimedean
