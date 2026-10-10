module

public import RequestProject.Archimedean.HeatTimeTriangle
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! New reconstruction, 2026-10-09; requires fresh Lean validation.
The tested Duhamel formula is derived from the ordinary integrated equation
for Q. Elapsed-time translation and absolute triangle Fubini are carried
out on actual Bochner integrals before applying the fixed test functionals. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory

namespace ArithCoh.Archimedean

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

theorem heatTestedDuhamel
    (ℓ : X →L[ℂ] ℂ) (m : Y →L[ℂ] ℂ)
    (Q E : ℝ → X →L[ℂ] X) (DQ : ℝ → X → Y) (u : ℝ → X) (t : ℝ)
    (hu : IntegrableOn u (Ioo 0 t))
    (hq : IntegrableOn (fun s => Q (t - s) (u s)) (Ioo 0 t))
    (hd : ∀ r ∈ Ioo 0 t, IntegrableOn (fun s => DQ (r - s) (u s)) (Ioo 0 r))
    (he : ∀ r ∈ Ioo 0 t, IntegrableOn (fun s => E (r - s) (u s)) (Ioo 0 r))
    (hdp : Integrable (fun p : ℝ × ℝ =>
        if p.2 < p.1 then m (DQ (p.1 - p.2) (u p.2)) else 0)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))))
    (hep : Integrable (fun p : ℝ × ℝ =>
        if p.2 < p.1 then ℓ (E (p.1 - p.2) (u p.2)) else 0)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))))
    (hEquation : ∀ s ∈ Ioo 0 t,
      ℓ (Q (t - s) (u s)) = ℓ (u s) +
        ∫ a in Ioo 0 (t - s), -m (DQ a (u s)) + ℓ (E a (u s))) :
    ℓ (∫ s in Ioo 0 t, Q (t - s) (u s)) =
      (∫ s in Ioo 0 t, ℓ (u s)) +
        ∫ r in Ioo 0 t,
          -m (∫ s in Ioo 0 r, DQ (r - s) (u s)) +
            ℓ (∫ s in Ioo 0 r, E (r - s) (u s)) := by
  let F : ℝ → ℝ → ℂ := fun r s => -m (DQ (r - s) (u s)) + ℓ (E (r - s) (u s))
  have hF : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then F p.1 p.2 else 0)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
    apply (hdp.neg.add hep).congr
    exact Eventually.of_forall fun p => by
      change -(if p.2 < p.1 then m (DQ (p.1 - p.2) (u p.2)) else 0) +
        (if p.2 < p.1 then ℓ (E (p.1 - p.2) (u p.2)) else 0) =
          if p.2 < p.1 then F p.1 p.2 else 0
      by_cases hp : p.2 < p.1
      · simp only [if_pos hp, F]
      · simp only [if_neg hp, neg_zero, add_zero]
  have hshift (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ℓ (Q (t - s) (u s)) = ℓ (u s) + ∫ r in Ioo s t, F r s := by
    rw [hEquation s hs]
    congr 1
    exact heatTimeTriangle_elapsed (fun a => -m (DQ a (u s)) + ℓ (E a (u s))) hs.2.le
  have hrow (r : ℝ) (hr : r ∈ Ioo 0 t) :
      (∫ s in Ioo 0 r, F r s) =
        -m (∫ s in Ioo 0 r, DQ (r - s) (u s)) +
          ℓ (∫ s in Ioo 0 r, E (r - s) (u s)) := by
    change (∫ s in Ioo 0 r, -m (DQ (r - s) (u s)) + ℓ (E (r - s) (u s))) = _
    have hneg : IntegrableOn (fun s => -m (DQ (r - s) (u s))) (Ioo 0 r) :=
      (m.integrable_comp (hd r hr)).neg
    rw [integral_add hneg (ℓ.integrable_comp (he r hr)),
      integral_neg, m.integral_comp_comm (hd r hr), ℓ.integral_comp_comm (he r hr)]
  calc
    _ = ∫ s in Ioo 0 t, ℓ (Q (t - s) (u s)) := (ℓ.integral_comp_comm hq).symm
    _ = ∫ s in Ioo 0 t, ℓ (u s) + ∫ r in Ioo s t, F r s :=
      setIntegral_congr_fun measurableSet_Ioo hshift
    _ = (∫ s in Ioo 0 t, ℓ (u s)) + ∫ s in Ioo 0 t, ∫ r in Ioo s t, F r s :=
      integral_add (ℓ.integrable_comp hu) (heatTimeTriangle_integrable_columns F t hF)
    _ = (∫ s in Ioo 0 t, ℓ (u s)) + ∫ r in Ioo 0 t, ∫ s in Ioo 0 r, F r s := by
      rw [heatTimeTriangle_integral_swap F t hF]
    _ = _ := by
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo hrow

end ArithCoh.Archimedean
