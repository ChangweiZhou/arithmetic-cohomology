import RequestProject.Siegel.KoecherFourier

/-! # Fourier uniqueness and boundedness at `i∞`

* `koecher_periodic_eq_zero`: a continuous periodic function with vanishing Fourier
  coefficients is zero (via `has_pointwise_sum_fourier_series_of_summable` on `AddCircle p`).
* `koecher_bdd_of_coeff_neg_zero`: a `p`-periodic holomorphic `φ` on the upper half-plane
  whose negative coefficients vanish is bounded on `Im z ≥ 1`.
-/

open Complex Set intervalIntegral
open scoped Interval Real

noncomputable section
namespace ArithCoh.Siegel

theorem koecherChar_ofReal (p : ℝ) (k : ℤ) (x : ℝ) :
    koecherChar p k (x : ℂ) = (fourier (T := p) (-k) (x : AddCircle p) : ℂ) := by
  rw [fourier_coe_apply, koecherChar]; congr 1; push_cast; ring

/-- The lift of a continuous `p`-periodic function to `C(AddCircle p, ℂ)`. -/
def koecherLift {p : ℝ} {ψ : ℝ → ℂ} (hc : Continuous ψ) (hper : Function.Periodic ψ p) :
    C(AddCircle p, ℂ) :=
  ⟨hper.lift, by
    change Continuous (fun x : AddCircle p => Quotient.liftOn' x ψ _)
    exact hc.quotient_liftOn' _⟩

theorem koecherLift_coe {p : ℝ} {ψ : ℝ → ℂ} (hc : Continuous ψ) (hper : Function.Periodic ψ p)
    (x : ℝ) : koecherLift hc hper (x : AddCircle p) = ψ x := rfl

theorem fourierCoeff_koecherLift {p : ℝ} (hp : 0 < p) {ψ : ℝ → ℂ} (hc : Continuous ψ)
    (hper : Function.Periodic ψ p) (l : ℤ) :
    haveI : Fact (0 < p) := ⟨hp⟩
    fourierCoeff (koecherLift hc hper) l =
      (1 / p : ℂ) * ∫ u in (0 : ℝ)..p, ψ u * koecherChar p l (u : ℂ) := by
  haveI : Fact (0 < p) := ⟨hp⟩
  rw [fourierCoeff_eq_intervalIntegral _ l 0, zero_add]
  simp only [koecherLift_coe, smul_eq_mul, koecherChar_ofReal]
  rw [← Complex.coe_smul, smul_eq_mul]
  congr 1
  · push_cast; ring
  · apply intervalIntegral.integral_congr; intro u _; ring

/-- **Fourier uniqueness.** A continuous `p`-periodic function with vanishing Fourier
coefficients vanishes. -/
theorem koecher_periodic_eq_zero {p : ℝ} (hp : 0 < p) {ψ : ℝ → ℂ} (hc : Continuous ψ)
    (hper : Function.Periodic ψ p)
    (h0 : ∀ l : ℤ, ∫ u in (0 : ℝ)..p, ψ u * koecherChar p l (u : ℂ) = 0) (u : ℝ) :
    ψ u = 0 := by
  haveI : Fact (0 < p) := ⟨hp⟩
  have hz : ∀ l : ℤ, fourierCoeff (koecherLift hc hper) l = 0 := by
    intro l; rw [fourierCoeff_koecherLift hp, h0 l, mul_zero]
  have hs := has_pointwise_sum_fourier_series_of_summable (f := koecherLift hc hper)
    (by rw [show fourierCoeff (koecherLift hc hper) = 0 from funext hz]; exact summable_zero)
    (u : AddCircle p)
  simp only [hz, zero_smul] at hs
  rw [← koecherLift_coe hc hper u]
  exact (hasSum_zero.unique hs).symm


theorem koecherChar_add_im (p : ℝ) (hp : 0 < p) (k : ℤ) (u y : ℝ) :
    koecherChar p k (u + y * I) = koecherChar p k (u : ℂ) * Real.exp (2 * π * k * y / p) := by
  unfold koecherChar
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring

/-- Summable majorant `S · exp(-π|l|/p)`. -/
theorem koecher_summable_majorant {p : ℝ} (hp : 0 < p) (S : ℝ) :
    Summable (fun l : ℤ => S * Real.exp (-π * |(l : ℝ)| / p)) := by
  have hr : Real.exp (-π / p) < 1 := by
    rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm, Real.exp_lt_exp]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hp
  have hg : Summable (fun n : ℕ => S * Real.exp (-π / p) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left S
  have e : ∀ n : ℕ, Real.exp (-π / p) ^ n = Real.exp (-π * |(n : ℝ)| / p) := by
    intro n; rw [← Real.exp_nat_mul]; congr 1; rw [abs_of_nonneg (Nat.cast_nonneg n)]; ring
  apply Summable.of_nat_of_neg
  · simpa [e] using hg
  · simpa [e, abs_neg] using hg

/-- **Boundedness at `i∞` from vanishing negative coefficients.** -/
theorem koecher_bdd_of_coeff_neg_zero {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ φ {z | 0 < z.im})
    (hper : ∀ z : ℂ, 0 < z.im → φ (p + z) = φ z)
    (hneg : ∀ k : ℤ, k < 0 → koecherCoeff φ p k 1 = 0) :
    ∃ B : ℝ, ∀ z : ℂ, 1 ≤ z.im → ‖φ z‖ ≤ B := by
  haveI : Fact (0 < p) := ⟨hp⟩
  -- continuity of horizontal lines
  have hline : ∀ y : ℝ, 0 < y → Continuous (fun x : ℝ => φ (x + y * I)) := by
    intro y hy
    refine hd.continuousOn.comp_continuous (by fun_prop) (fun x => ?_)
    simp [hy]
  obtain ⟨S, hS⟩ := (isCompact_uIcc (a := (0:ℝ)) (b := p)).exists_bound_of_continuousOn
    (hline (1/2) (by norm_num)).continuousOn
  -- shift invariance
  have hshift : ∀ k : ℤ, ∀ y : ℝ, 0 < y → koecherCoeff φ p k y = koecherCoeff φ p k (1/2) := by
    intro k y hy
    apply koecherCoeff_shift hp k
    · refine hd.mono (fun z hz => ?_)
      rw [Complex.mem_reProdIm] at hz
      have := hz.2; simp only [Set.mem_setOf_eq]
      rcases Set.mem_uIcc.mp this with h | h <;> linarith [h.1, h.2]
    · intro y' hy'
      have hy'0 : 0 < y' := by
        rcases Set.mem_uIcc.mp hy' with h | h <;> linarith [h.1, h.2]
      simpa using hper (y' * I) (by simpa using hy'0)
  refine ⟨∑' l : ℤ, S * Real.exp (-π * |(l : ℝ)| / p), fun z hz => ?_⟩
  have hy : 0 < z.im := by linarith
  set ψ : ℝ → ℂ := fun x => φ (x + z.im * I)
  have hψc : Continuous ψ := hline z.im hy
  have hψp : Function.Periodic ψ p := by
    intro x; simp only [ψ]; push_cast
    rw [show (x : ℂ) + p + z.im * I = p + (x + z.im * I) by ring]
    exact hper _ (by simpa using hy)
  set F := koecherLift hψc hψp
  have hcoef : ∀ l : ℤ, fourierCoeff F l =
      (1 / p : ℂ) * (koecherCoeff φ p l z.im * Real.exp (-(2 * π * l * z.im / p))) := by
    intro l
    rw [fourierCoeff_koecherLift hp]
    congr 1
    unfold koecherCoeff
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr; intro u _
    simp only [ψ]
    rw [koecherChar_add_im p hp, mul_assoc, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hbd : ∀ l : ℤ, ‖fourierCoeff F l‖ ≤ S * Real.exp (-π * |(l : ℝ)| / p) := by
    intro l
    rcases lt_or_ge l 0 with hl | hl
    · rw [hcoef, hshift l z.im hy, ← hshift l 1 one_pos, hneg l hl]
      simp only [zero_mul, mul_zero, norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans (hS 0 (by simp [hp.le]))) (Real.exp_pos _).le
    · rw [hcoef, hshift l z.im hy, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have h1 := norm_koecherCoeff_le hp l (1/2) S (fun x hx => hS x hx)
      have hl' : (0:ℝ) ≤ l := by exact_mod_cast hl
      rw [abs_of_nonneg hl']
      calc ‖(1 / p : ℂ)‖ * (‖koecherCoeff φ p l (1 / 2)‖ * Real.exp (-(2 * π * l * z.im / p)))
          ≤ (1 / p) * ((S * Real.exp (2 * π * l * (1/2) / p) * p) *
              Real.exp (-(2 * π * l * z.im / p))) := by
            rw [show ‖(1 / p : ℂ)‖ = 1 / p by
              rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] ]
            gcongr
        _ = S * Real.exp (2 * π * l * (1/2 - z.im) / p) := by
            rw [mul_comm (S * _) p, mul_assoc p]
            field_simp
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ S * Real.exp (-π * l / p) := by
            have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by simp [hp.le]))
            have : 2 * π * l * (1/2 - z.im) ≤ -π * l := by
              nlinarith [mul_nonneg (mul_nonneg hl' (sub_nonneg.mpr hz)) Real.pi_pos.le]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right this hp.le)) hS0
  have hsum : Summable (fourierCoeff F) :=
    Summable.of_norm_bounded (koecher_summable_majorant hp S) hbd
  have hs := has_pointwise_sum_fourier_series_of_summable hsum (z.re : AddCircle p)
  have hz' : φ z = F (z.re : AddCircle p) := by
    rw [koecherLift_coe]; simp only [ψ]; congr 1; exact (Complex.re_add_im z).symm
  have hf1 : ∀ l : ℤ, ‖(fourier l) (z.re : AddCircle p)‖ = 1 := by
    intro l; rw [fourier_apply, Circle.norm_coe]
  rw [hz', ← hs.tsum_eq]
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · refine Summable.of_norm_bounded (koecher_summable_majorant hp S) (fun l => ?_)
    rw [norm_norm, norm_smul, hf1, mul_one]; exact hbd l
  · refine Summable.tsum_le_tsum (fun l => ?_) ?_ (koecher_summable_majorant hp S)
    · rw [norm_smul, hf1, mul_one]; exact hbd l
    · refine Summable.of_norm_bounded (koecher_summable_majorant hp S) (fun l => ?_)
      rw [norm_norm, norm_smul, hf1, mul_one]; exact hbd l

end ArithCoh.Siegel
