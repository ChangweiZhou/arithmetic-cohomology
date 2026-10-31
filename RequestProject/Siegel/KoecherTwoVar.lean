import RequestProject.Siegel.Koecher2VarVanish

/-! # Two-variable Koecher boundedness

`KoecherHyp.bdd`: under `KoecherHyp F N`, the slice `z ↦ F z 0` is bounded on `Im z ≥ 1`.
(Negative coefficients vanish for every real `w`, by Fourier uniqueness in `w`.)
-/

open Complex Set intervalIntegral MeasureTheory
open scoped Interval Real

noncomputable section
namespace ArithCoh.Siegel

namespace KoecherHyp

variable {F : ℂ → ℂ → ℂ} {N : ℕ}

/-- For `k < 0` the one-variable coefficient of `z ↦ F z u` vanishes for real `u`. -/
theorem coeff_neg_zero (hF : KoecherHyp F N) {k : ℤ} (hk : k < 0) (u : ℝ) :
    koecherCoeff (fun z => F z u) N k 1 = 0 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hF.pos
  set ψ : ℝ → ℂ := fun u => koecherCoeff (fun z => F z u) N k 1
  have hψc : Continuous ψ := by
    have hc := hF.cont_line (y := 1) (v := 0) (by norm_num)
    have h2 : Continuous (fun q : ℝ × ℝ => F (q.2 + (1:ℝ) * I) (q.1 + (0:ℝ) * I) *
        koecherChar N k (q.2 + (1:ℝ) * I)) :=
      (hc.comp continuous_swap).mul
        ((differentiable_koecherChar N k).continuous.comp (by fun_prop))
    have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (u x : ℝ) => F (x + (1:ℝ) * I) (u + (0:ℝ) * I) * koecherChar N k (x + (1:ℝ) * I))
      (μ := MeasureTheory.volume) h2 0 N
    simpa [ψ, koecherCoeff] using this
  have hψp : Function.Periodic ψ N := by
    intro u
    simp only [ψ, koecherCoeff]
    apply intervalIntegral.integral_congr; intro x _
    simp only
    have := hF.per_w (x + (1:ℝ) * I) u (by simp [KoecherDom])
    push_cast at this ⊢; rw [this]
  have h0 : ∀ l : ℤ, ∫ u in (0 : ℝ)..N, ψ u * koecherChar N l (u : ℂ) = 0 := by
    intro l
    have := coeff2_neg_zero hF hk l
    unfold koecherCoeff2 at this
    simpa [ψ] using this
  exact koecher_periodic_eq_zero hNpos hψc hψp h0 u

/-- **Two-variable Koecher boundedness**: `z ↦ F z 0` is bounded on `Im z ≥ 1`. -/
theorem bdd (hF : KoecherHyp F N) : ∃ B : ℝ, ∀ z : ℂ, 1 ≤ z.im → ‖F z 0‖ ≤ B := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hF.pos
  refine koecher_bdd_of_coeff_neg_zero hNpos (φ := fun z => F z 0) ?_ ?_ ?_
  · intro z hz
    exact (hF.diff_z z 0 (by simpa [KoecherDom] using hz)).differentiableWithinAt
  · intro z hz
    have := hF.per_z z 0 (by simpa [KoecherDom] using hz)
    simp only; rw [add_comm]; exact_mod_cast this
  · intro k hk
    simpa using coeff_neg_zero hF hk 0

end KoecherHyp

end ArithCoh.Siegel
