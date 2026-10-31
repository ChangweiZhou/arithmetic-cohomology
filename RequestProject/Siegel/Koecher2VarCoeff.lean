import RequestProject.Siegel.KoecherFourierBound

/-! # Two-variable Fourier coefficients for the Koecher argument

The genus-2 slice `(z, w) ↦ f(Z(z, w))` of a Siegel-invariant function lives on
`KoecherDom z w : (Im w)² < Im z`. `KoecherHyp F N` records: continuity, separate
holomorphy, `N`-periodicity in `z` and `w`, and the unipotent transformation
`F(z + 2mw + m²i, w + mi) = c · F(z, w)` (`m = nN`, `‖c‖ = 1`).

* `koecherCoeff2 F N k l y v`: the coefficient at height `(y, v)`;
* `coeff2_shift_y`, `coeff2_shift_v`: independence of the height (Cauchy, Fubini).
-/

open Complex Set intervalIntegral MeasureTheory
open scoped Interval Real

noncomputable section
namespace ArithCoh.Siegel

/-- Fubini for a continuous function on a rectangle. -/
theorem koecher_integral_swap {G : ℝ → ℝ → ℂ} (hG : Continuous (Function.uncurry G))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ x in a..b, ∫ u in c..d, G x u = ∫ u in c..d, ∫ x in a..b, G x u := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- The domain `Im z > (Im w)²` (the genus-2 Siegel condition in the coordinates used below). -/
def KoecherDom (z w : ℂ) : Prop := w.im ^ 2 < z.im

/-- Two-variable Fourier coefficient at height `(y, v)`. -/
def koecherCoeff2 (F : ℂ → ℂ → ℂ) (N : ℕ) (k l : ℤ) (y v : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..N, koecherCoeff (fun z => F z (u + v * I)) N k y * koecherChar N l (u + v * I)

/-- Standing hypotheses on the two-variable function. -/
structure KoecherHyp (F : ℂ → ℂ → ℂ) (N : ℕ) : Prop where
  pos : 0 < N
  cont : ContinuousOn (fun q : ℂ × ℂ => F q.1 q.2) {q | KoecherDom q.1 q.2}
  diff_z : ∀ z w, KoecherDom z w → DifferentiableAt ℂ (fun z' => F z' w) z
  diff_w : ∀ z w, KoecherDom z w → DifferentiableAt ℂ (fun w' => F z w') w
  per_z : ∀ z w, KoecherDom z w → F (z + N) w = F z w
  per_w : ∀ z w, KoecherDom z w → F z (w + N) = F z w
  per_U : ∀ n : ℕ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z w, KoecherDom z w →
    F (z + 2 * ((n * N : ℕ) : ℂ) * w + ((n * N : ℕ) : ℂ) ^ 2 * I) (w + ((n * N : ℕ) : ℂ) * I) =
      c * F z w

namespace KoecherHyp

variable {F : ℂ → ℂ → ℂ} {N : ℕ}

theorem dom_mk {x u y v : ℝ} (h : v ^ 2 < y) : KoecherDom (x + y * I) (u + v * I) := by
  simpa [KoecherDom] using h

theorem cont_line (hF : KoecherHyp F N) {y v : ℝ} (h : v ^ 2 < y) :
    Continuous (Function.uncurry fun (x u : ℝ) => F (x + y * I) (u + v * I)) := by
  have : Continuous fun q : ℝ × ℝ => ((q.1 : ℂ) + y * I, (q.2 : ℂ) + v * I) := by fun_prop
  refine hF.cont.comp_continuous this (fun q => ?_)
  exact dom_mk h

/-- `y`-independence. -/
theorem coeff2_shift_y (hF : KoecherHyp F N) (k l : ℤ) {y₁ y₂ v : ℝ} (h₁ : v ^ 2 < y₁)
    (h₂ : v ^ 2 < y₂) : koecherCoeff2 F N k l y₁ v = koecherCoeff2 F N k l y₂ v := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hF.pos
  unfold koecherCoeff2
  apply intervalIntegral.integral_congr
  intro u _
  simp only
  congr 1
  have hy : ∀ y ∈ [[y₁, y₂]], v ^ 2 < y := by
    intro y hy
    rcases Set.mem_uIcc.mp hy with h | h <;> linarith [h.1, h.2]
  apply koecherCoeff_shift hN k
  · intro z hz
    rw [Complex.mem_reProdIm] at hz
    refine (hF.diff_z z _ ?_).differentiableWithinAt
    have := hy _ hz.2
    simpa [KoecherDom] using this
  · intro y hy'
    have := hF.per_z (y * I) (u + v * I) (by simpa [KoecherDom] using hy y hy')
    rw [add_comm] at this; exact this


theorem coeff2_eq_swap (hF : KoecherHyp F N) (k l : ℤ) {y v : ℝ} (h : v ^ 2 < y) :
    koecherCoeff2 F N k l y v =
      ∫ x in (0 : ℝ)..N, koecherCoeff (fun w => F (x + y * I) w) N l v *
        koecherChar N k (x + y * I) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hG : Continuous (Function.uncurry fun (x u : ℝ) =>
      F (x + y * I) (u + v * I) * koecherChar N k (x + y * I) * koecherChar N l (u + v * I)) := by
    have h1 := hF.cont_line h
    have h2 : Continuous (fun q : ℝ × ℝ => koecherChar N k ((q.1 : ℂ) + y * I)) :=
      (differentiable_koecherChar N k).continuous.comp (by fun_prop)
    have h3 : Continuous (fun q : ℝ × ℝ => koecherChar N l ((q.2 : ℂ) + v * I)) :=
      (differentiable_koecherChar N l).continuous.comp (by fun_prop)
    exact (h1.mul h2).mul h3
  unfold koecherCoeff2 koecherCoeff
  have e1 : (∫ u in (0 : ℝ)..N, (∫ x in (0 : ℝ)..N, F (x + y * I) (u + v * I) *
      koecherChar N k (x + y * I)) * koecherChar N l (u + v * I)) =
      ∫ u in (0 : ℝ)..N, ∫ x in (0 : ℝ)..N, F (x + y * I) (u + v * I) *
        koecherChar N k (x + y * I) * koecherChar N l (u + v * I) := by
    apply intervalIntegral.integral_congr; intro u _
    simp only; rw [← intervalIntegral.integral_mul_const]
  have e2 : (∫ x in (0 : ℝ)..N, (∫ u in (0 : ℝ)..N, F (x + y * I) (u + v * I) *
      koecherChar N l (u + v * I)) * koecherChar N k (x + y * I)) =
      ∫ x in (0 : ℝ)..N, ∫ u in (0 : ℝ)..N, F (x + y * I) (u + v * I) *
        koecherChar N k (x + y * I) * koecherChar N l (u + v * I) := by
    apply intervalIntegral.integral_congr; intro x _
    simp only; rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr; intro u _
    simp only; ring
  rw [e1, e2, koecher_integral_swap hG hN hN]

/-- `v`-independence (Fubini, then Cauchy in `w`). -/
theorem coeff2_shift_v (hF : KoecherHyp F N) (k l : ℤ) {y v₁ v₂ : ℝ} (h₁ : v₁ ^ 2 < y)
    (h₂ : v₂ ^ 2 < y) : koecherCoeff2 F N k l y v₁ = koecherCoeff2 F N k l y v₂ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hF.pos
  rw [coeff2_eq_swap hF k l h₁, coeff2_eq_swap hF k l h₂]
  apply intervalIntegral.integral_congr
  intro x _
  simp only
  congr 1
  have hv : ∀ v ∈ [[v₁, v₂]], v ^ 2 < y := by
    intro v hv
    rcases Set.mem_uIcc.mp hv with h | h
    · rcases le_total 0 v with h0 | h0
      · nlinarith [h.1, h.2]
      · nlinarith [h.1, h.2]
    · rcases le_total 0 v with h0 | h0
      · nlinarith [h.1, h.2]
      · nlinarith [h.1, h.2]
  apply koecherCoeff_shift hN l
  · intro w hw
    rw [Complex.mem_reProdIm] at hw
    refine (hF.diff_w _ w ?_).differentiableWithinAt
    have := hv _ hw.2
    simpa [KoecherDom] using this
  · intro v hv'
    have := hF.per_w (x + y * I) (v * I) (by simpa [KoecherDom] using hv v hv')
    rw [add_comm (v * I : ℂ)] at this; exact this


end KoecherHyp

end ArithCoh.Siegel
