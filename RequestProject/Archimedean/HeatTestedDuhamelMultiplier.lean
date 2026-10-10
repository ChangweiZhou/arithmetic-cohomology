module

public import RequestProject.Archimedean.HeatTestedDuhamel
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Duhamel with the genuine local cutoff multiplier at time zero.
Its tested correction retains the explicit (I-M) Phi defect. This is the
multiplier variant needed to attach the actual compact-cutoff local kernel
before comparison with the original heat family. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory

namespace ArithCoh.Archimedean

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

theorem heatTestedDuhamelMultiplier
    (ℓ : X →L[ℂ] ℂ) (m : Y →L[ℂ] ℂ)
    (M : X →L[ℂ] X) (Q E : ℝ → X →L[ℂ] X) (DQ : ℝ → X → Y) (u : ℝ → X) (t : ℝ)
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
      ℓ (Q (t - s) (u s)) = ℓ (M (u s)) +
        ∫ a in Ioo 0 (t - s), -m (DQ a (u s)) + ℓ (E a (u s))) :
    ℓ (∫ s in Ioo 0 t, Q (t - s) (u s)) =
      (∫ s in Ioo 0 t, ℓ (M (u s))) +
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
      ℓ (Q (t - s) (u s)) = ℓ (M (u s)) + ∫ r in Ioo s t, F r s := by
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
    _ = ∫ s in Ioo 0 t, ℓ (M (u s)) + ∫ r in Ioo s t, F r s :=
      setIntegral_congr_fun measurableSet_Ioo hshift
    _ = (∫ s in Ioo 0 t, ℓ (M (u s))) + ∫ s in Ioo 0 t, ∫ r in Ioo s t, F r s :=
      integral_add (ℓ.integrable_comp (M.integrable_comp hu)) (heatTimeTriangle_integrable_columns F t hF)
    _ = (∫ s in Ioo 0 t, ℓ (M (u s))) + ∫ r in Ioo 0 t, ∫ s in Ioo 0 r, F r s := by
      rw [heatTimeTriangle_integral_swap F t hF]
    _ = _ := by
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo hrow


theorem heatTestedVolterraMultiplierDefect
    (ℓ : X →L[ℂ] ℂ) (m : Y →L[ℂ] ℂ) (M : X →L[ℂ] X)
    (t : ℝ) (f q w : X) (dq dw : ℝ → Y) (e φ eφ : ℝ → X)
    (hdq : Integrable dq (volume.restrict (Ioo 0 t)))
    (hdw : Integrable dw (volume.restrict (Ioo 0 t)))
    (hφ : Integrable φ (volume.restrict (Ioo 0 t)))
    (heφ : Integrable eφ (volume.restrict (Ioo 0 t)))
    (hInitial : ℓ q = ℓ (M f) + ∫ r in Ioo 0 t, -m (dq r) + ℓ (e r))
    (hDuhamel : ℓ w = (∫ r in Ioo 0 t, ℓ (M (φ r))) +
      ∫ r in Ioo 0 t, -m (dw r) + ℓ (eφ r))
    (hResolvent : ∀ r ∈ Ioo 0 t, e r = φ r + eφ r) :
    ℓ (q - w) = ℓ (M f) - (∫ r in Ioo 0 t, m (dq r - dw r)) +
      ∫ r in Ioo 0 t, ℓ (φ r - M (φ r)) := by
  have he : Integrable e (volume.restrict (Ioo 0 t)) := by
    apply (hφ.add heφ).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (hResolvent r hr).symm
  have hnegdq : Integrable (fun r => -m (dq r)) (volume.restrict (Ioo 0 t)) :=
    (m.integrable_comp hdq).neg
  have hnegdw : Integrable (fun r => -m (dw r)) (volume.restrict (Ioo 0 t)) :=
    (m.integrable_comp hdw).neg
  have hres : (∫ r in Ioo 0 t, ℓ (e r)) =
      (∫ r in Ioo 0 t, ℓ (φ r)) + ∫ r in Ioo 0 t, ℓ (eφ r) := by
    calc
      _ = ∫ r in Ioo 0 t, ℓ (φ r) + ℓ (eφ r) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r hr
        change ℓ (e r) = ℓ (φ r) + ℓ (eφ r)
        rw [hResolvent r hr, map_add]
      _ = _ := integral_add (ℓ.integrable_comp hφ) (ℓ.integrable_comp heφ)
  have hdiff : (∫ r in Ioo 0 t, m (dq r - dw r)) =
      (∫ r in Ioo 0 t, m (dq r)) - ∫ r in Ioo 0 t, m (dw r) := by
    simp_rw [map_sub]
    exact integral_sub (m.integrable_comp hdq) (m.integrable_comp hdw)
  have hdefect : (∫ r in Ioo 0 t, ℓ (φ r - M (φ r))) =
      (∫ r in Ioo 0 t, ℓ (φ r)) - ∫ r in Ioo 0 t, ℓ (M (φ r)) := by
    simp_rw [map_sub]
    exact integral_sub (ℓ.integrable_comp hφ) (ℓ.integrable_comp (M.integrable_comp hφ))
  rw [integral_add hnegdq (ℓ.integrable_comp he), integral_neg] at hInitial
  rw [integral_add hnegdw (ℓ.integrable_comp heφ), integral_neg] at hDuhamel
  rw [map_sub, hInitial, hDuhamel, hdiff, hdefect, hres]
  ring

end ArithCoh.Archimedean
