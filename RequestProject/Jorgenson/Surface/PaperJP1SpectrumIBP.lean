module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import RequestProject.Archimedean.ChartWirtinger

/-!
# Integration by parts on `ℂ` with decay at infinity (no boundary term)

* `integrable_of_decay`: a continuous function on a finite-dimensional space with
  `‖φ x‖ ≤ C ‖x‖^{-n}` for `‖x‖ ≥ 1`, `n > dim`, is integrable.
* `ibp_dir`: for `C¹` functions `F, G` on `ℂ` with `F·G = O(|z|^{-2})` (so every horizontal and
  vertical slice of `F G` is integrable and tends to `0`) and `F · ∂ᵥG`, `∂ᵥF · G` integrable,
  `∫ F ∂ᵥG = −∫ ∂ᵥF · G` for `v = 1` and `v = I` (Fubini, then one-dimensional integration by
  parts on each slice; the vertical case by the rotation `z ↦ I z`).
* `ibp_dbar`: the same for the Wirtinger derivative `∂̄ = (∂₁ + I ∂_I)/2`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.PaperJ.P1Spectrum

/-! ### Integrability from decay -/

section Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem integrable_of_decay {φ : E → ℂ} (hc : Continuous φ) {n : ℕ}
    (hn : (Module.finrank ℝ E : ℝ) < n) {C : ℝ}
    (hC : ∀ x, 1 ≤ ‖x‖ → ‖φ x‖ ≤ C / ‖x‖ ^ n) : Integrable φ μ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    hc.norm.continuousOn
  set K : ℝ := 2 ^ n * (max M 0 + max C 0)
  have hint : Integrable (fun x : E => K * (1 + ‖x‖) ^ (-(n : ℝ))) μ :=
    (integrable_one_add_norm hn).const_mul K
  refine hint.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hpos : 0 < 1 + ‖x‖ := by positivity
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
  have hK : 0 ≤ max M 0 + max C 0 := by positivity
  by_cases hx : ‖x‖ ≤ 1
  · have h1 : ‖φ x‖ ≤ max M 0 := by
      have := hM x (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx)
      rw [norm_norm] at this
      exact this.trans (le_max_left _ _)
    have h2 : (1 + ‖x‖) ^ n ≤ 2 ^ n := pow_le_pow_left₀ hpos.le (by linarith) n
    have h3 : 1 ≤ 2 ^ n * ((1 + ‖x‖) ^ n)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
    calc ‖φ x‖ ≤ max M 0 + max C 0 := h1.trans (by linarith [le_max_right C 0])
      _ = (max M 0 + max C 0) * 1 := by ring
      _ ≤ (max M 0 + max C 0) * (2 ^ n * ((1 + ‖x‖) ^ n)⁻¹) := by gcongr
      _ = K * ((1 + ‖x‖) ^ n)⁻¹ := by simp only [K]; ring
  · push_neg at hx
    have h1 := hC x hx.le
    have hxpos : 0 < ‖x‖ := by linarith
    have h2 : C / ‖x‖ ^ n ≤ max C 0 / ‖x‖ ^ n := by gcongr; exact le_max_left _ _
    have h3 : max C 0 / ‖x‖ ^ n ≤ max C 0 * (2 ^ n * ((1 + ‖x‖) ^ n)⁻¹) := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul]
      calc (1 + ‖x‖) ^ n ≤ (2 * ‖x‖) ^ n := pow_le_pow_left₀ hpos.le (by linarith) n
        _ = 2 ^ n * ‖x‖ ^ n := by rw [mul_pow]
    calc ‖φ x‖ ≤ max C 0 * (2 ^ n * ((1 + ‖x‖) ^ n)⁻¹) := h1.trans (h2.trans h3)
      _ ≤ (max M 0 + max C 0) * (2 ^ n * ((1 + ‖x‖) ^ n)⁻¹) := by
          gcongr; linarith [le_max_right M 0]
      _ = K * ((1 + ‖x‖) ^ n)⁻¹ := by simp only [K]; ring

end Decay

/-! ### Integration by parts along `x` -/

/-- The horizontal line through `iy`. -/
def hline (y x : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

theorem hasDerivAt_hline (y x : ℝ) : HasDerivAt (hline y) 1 x := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) ((1 : ℝ) : ℂ) x :=
    ((hasDerivAt_id x).ofReal_comp).add_const _
  unfold hline
  convert h using 1

theorem continuous_hline (y : ℝ) : Continuous (hline y) := by
  unfold hline; fun_prop

theorem norm_le_norm_hline (y x : ℝ) : ‖x‖ ≤ ‖hline y x‖ := by
  have : (hline y x).re = x := by simp [hline]
  calc ‖x‖ = |(hline y x).re| := by rw [this, Real.norm_eq_abs]
    _ ≤ ‖hline y x‖ := Complex.abs_re_le_norm _

theorem integral_complex_eq_prod (φ : ℂ → ℂ) :
    ∫ z, φ z = ∫ p : ℝ × ℝ, φ (hline p.2 p.1) := by
  have h := (Complex.volume_preserving_equiv_real_prod.symm).integral_comp' φ
  rw [← h]
  congr 1
  funext p
  rw [Complex.measurableEquivRealProd_symm_apply]
  congr 1
  apply Complex.ext <;> simp [hline]

theorem integrable_complex_iff_prod (φ : ℂ → ℂ) :
    Integrable φ ↔ Integrable (fun p : ℝ × ℝ => φ (hline p.2 p.1)) := by
  have h := (Complex.volume_preserving_equiv_real_prod.symm).integrable_comp_emb
    (Complex.measurableEquivRealProd.symm.measurableEmbedding) (g := φ)
  rw [← h]
  apply integrable_congr
  filter_upwards with p
  simp only [Function.comp_apply, Complex.measurableEquivRealProd_symm_apply]
  congr 1
  apply Complex.ext <;> simp [hline]

theorem ibp_one {F G : ℂ → ℂ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (h1 : Integrable fun z => F z * fderiv ℝ G z 1)
    (h2 : Integrable fun z => fderiv ℝ F z 1 * G z)
    {C : ℝ} (h3 : ∀ z, 1 ≤ ‖z‖ → ‖F z * G z‖ ≤ C / ‖z‖ ^ 2) :
    ∫ z, F z * fderiv ℝ G z 1 = -∫ z, fderiv ℝ F z 1 * G z := by
  rw [integral_complex_eq_prod, integral_complex_eq_prod, Measure.volume_eq_prod,
    integral_prod_symm, integral_prod_symm, ← integral_neg]
  rotate_left
  · rw [← Measure.volume_eq_prod]; exact (integrable_complex_iff_prod _).mp h2
  · rw [← Measure.volume_eq_prod]; exact (integrable_complex_iff_prod _).mp h1
  have i1 := ((integrable_complex_iff_prod _).mp h1)
  have i2 := ((integrable_complex_iff_prod _).mp h2)
  rw [Measure.volume_eq_prod] at i1 i2
  apply integral_congr_ae
  filter_upwards [i1.prod_left_ae, i2.prod_left_ae] with y hy1 hy2
  have h3' : ∀ z, 1 ≤ ‖z‖ → ‖F z * G z‖ ≤ max C 0 / ‖z‖ ^ 2 := fun z hz =>
    (h3 z hz).trans (by gcongr; exact le_max_left _ _)
  have hFG : Integrable (fun x : ℝ => F (hline y x) * G (hline y x)) := by
    refine integrable_of_decay (n := 2) ?_ (by simp) (C := max C 0) fun x hx => ?_
    · exact ((hF.continuous.comp (continuous_hline y)).mul (hG.continuous.comp (continuous_hline y)))
    · have h4 := norm_le_norm_hline y x
      have hx' : 1 ≤ ‖hline y x‖ := hx.trans h4
      have hxpos : 0 < ‖x‖ := by linarith
      exact (h3' _ hx').trans (div_le_div_of_nonneg_left (le_max_right _ _) (by positivity)
        (pow_le_pow_left₀ hxpos.le h4 2))
  have hu : ∀ x, HasDerivAt (fun x => F (hline y x)) (fderiv ℝ F (hline y x) 1) x := fun x =>
    (hF _).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_hline y x)
  have hv : ∀ x, HasDerivAt (fun x => G (hline y x)) (fderiv ℝ G (hline y x) 1) x := fun x =>
    (hG _).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_hline y x)
  exact integral_mul_deriv_eq_deriv_mul_of_integrable hu hv hy1 hy2 hFG

/-! ### Integration by parts along `y` -/

theorem hasDerivAt_hline_im (x y : ℝ) : HasDerivAt (fun y => hline y x) Complex.I y := by
  have h : HasDerivAt (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) (((1 : ℝ) : ℂ) * Complex.I) y :=
    (((hasDerivAt_id y).ofReal_comp).mul_const Complex.I).const_add _
  unfold hline
  convert h using 1
  simp

theorem continuous_hline_im (x : ℝ) : Continuous (fun y : ℝ => hline y x) := by
  unfold hline; fun_prop

theorem norm_le_norm_hline_im (y x : ℝ) : ‖y‖ ≤ ‖hline y x‖ := by
  have : (hline y x).im = y := by simp [hline]
  calc ‖y‖ = |(hline y x).im| := by rw [this, Real.norm_eq_abs]
    _ ≤ ‖hline y x‖ := Complex.abs_im_le_norm _

theorem ibp_I {F G : ℂ → ℂ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (h1 : Integrable fun z => F z * fderiv ℝ G z Complex.I)
    (h2 : Integrable fun z => fderiv ℝ F z Complex.I * G z)
    {C : ℝ} (h3 : ∀ z, 1 ≤ ‖z‖ → ‖F z * G z‖ ≤ C / ‖z‖ ^ 2) :
    ∫ z, F z * fderiv ℝ G z Complex.I = -∫ z, fderiv ℝ F z Complex.I * G z := by
  rw [integral_complex_eq_prod, integral_complex_eq_prod, Measure.volume_eq_prod,
    integral_prod, integral_prod, ← integral_neg]
  rotate_left
  · rw [← Measure.volume_eq_prod]; exact (integrable_complex_iff_prod _).mp h2
  · rw [← Measure.volume_eq_prod]; exact (integrable_complex_iff_prod _).mp h1
  have i1 := ((integrable_complex_iff_prod _).mp h1)
  have i2 := ((integrable_complex_iff_prod _).mp h2)
  rw [Measure.volume_eq_prod] at i1 i2
  apply integral_congr_ae
  filter_upwards [i1.prod_right_ae, i2.prod_right_ae] with x hx1 hx2
  have h3' : ∀ z, 1 ≤ ‖z‖ → ‖F z * G z‖ ≤ max C 0 / ‖z‖ ^ 2 := fun z hz =>
    (h3 z hz).trans (by gcongr; exact le_max_left _ _)
  have hFG : Integrable (fun y : ℝ => F (hline y x) * G (hline y x)) := by
    refine integrable_of_decay (n := 2) ?_ (by simp) (C := max C 0) fun y hy => ?_
    · exact ((hF.continuous.comp (continuous_hline_im x)).mul
        (hG.continuous.comp (continuous_hline_im x)))
    · have h4 := norm_le_norm_hline_im y x
      have hy' : 1 ≤ ‖hline y x‖ := hy.trans h4
      have hypos : 0 < ‖y‖ := by linarith
      exact (h3' _ hy').trans (div_le_div_of_nonneg_left (le_max_right _ _) (by positivity)
        (pow_le_pow_left₀ hypos.le h4 2))
  have hu : ∀ y, HasDerivAt (fun y => F (hline y x)) (fderiv ℝ F (hline y x) Complex.I) y :=
    fun y => (hF _).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_hline_im x y)
  have hv : ∀ y, HasDerivAt (fun y => G (hline y x)) (fderiv ℝ G (hline y x) Complex.I) y :=
    fun y => (hG _).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_hline_im x y)
  exact integral_mul_deriv_eq_deriv_mul_of_integrable hu hv hx1 hx2 hFG

/-! ### The Wirtinger form -/

/-- **Integration by parts for `∂̄` on `ℂ`** with decay at infinity. -/
theorem ibp_dbar {F G : ℂ → ℂ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (h1 : Integrable fun z => F z * fderiv ℝ G z 1)
    (h1' : Integrable fun z => F z * fderiv ℝ G z Complex.I)
    (h2 : Integrable fun z => fderiv ℝ F z 1 * G z)
    (h2' : Integrable fun z => fderiv ℝ F z Complex.I * G z)
    {C : ℝ} (h3 : ∀ z, 1 ≤ ‖z‖ → ‖F z * G z‖ ≤ C / ‖z‖ ^ 2) :
    ∫ z, F z * localDbar G z = -∫ z, localDbar F z * G z := by
  have e1 : (fun z => F z * localDbar G z) = fun z =>
      (2 : ℂ)⁻¹ * (F z * fderiv ℝ G z 1) + ((2 : ℂ)⁻¹ * Complex.I) * (F z * fderiv ℝ G z Complex.I) := by
    funext z; simp only [localDbar, dbarCoefficient_apply]; ring
  have e2 : (fun z => localDbar F z * G z) = fun z =>
      (2 : ℂ)⁻¹ * (fderiv ℝ F z 1 * G z) + ((2 : ℂ)⁻¹ * Complex.I) * (fderiv ℝ F z Complex.I * G z) := by
    funext z; simp only [localDbar, dbarCoefficient_apply]; ring
  rw [e1, e2, integral_add (h1.const_mul _) (h1'.const_mul _),
    integral_add (h2.const_mul _) (h2'.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, ibp_one hF hG h1 h2 h3, ibp_I hF hG h1' h2' h3]
  ring

/-! ### Decay of functions smooth at infinity -/

theorem norm_smul_one_le (a : ℂ) : ‖a • (1 : ℂ →L[ℝ] ℂ)‖ ≤ ‖a‖ := by
  refine (norm_smul_le a (1 : ℂ →L[ℝ] ℂ)).trans ?_
  have : ‖(1 : ℂ →L[ℝ] ℂ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg a]

/-- The derivative of `z ↦ ψ(1/z) (1/z)^m` at `z ≠ 0`. -/
theorem hasFDerivAt_inv_pow {ψ : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (hψ : DifferentiableAt ℝ ψ z⁻¹)
    (m : ℕ) :
    HasFDerivAt (fun z => ψ z⁻¹ * z⁻¹ ^ m)
      (ψ z⁻¹ • (((m : ℂ) * z⁻¹ ^ (m - 1) * -(z ^ 2)⁻¹) • (1 : ℂ →L[ℝ] ℂ)) +
        z⁻¹ ^ m • (fderiv ℝ ψ z⁻¹).comp ((-(z ^ 2)⁻¹) • (1 : ℂ →L[ℝ] ℂ))) z := by
  have hinv : HasDerivAt (fun z : ℂ => z⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz
  have h1 : HasFDerivAt (fun z => ψ z⁻¹) ((fderiv ℝ ψ z⁻¹).comp ((-(z ^ 2)⁻¹) • (1 : ℂ →L[ℝ] ℂ))) z :=
    hψ.hasFDerivAt.comp z hinv.complexToReal_fderiv
  have h2 : HasDerivAt (fun z : ℂ => z⁻¹ ^ m) ((m : ℂ) * z⁻¹ ^ (m - 1) * -(z ^ 2)⁻¹) z :=
    (hinv.pow m)
  exact h1.mul h2.complexToReal_fderiv

theorem decay_inv_pow {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → ‖ψ z⁻¹ * z⁻¹ ^ m‖ ≤ C / ‖z‖ ^ m ∧
      ‖fderiv ℝ (fun z => ψ z⁻¹ * z⁻¹ ^ m) z‖ ≤ C * (m / ‖z‖ ^ (m + 1) + 1 / ‖z‖ ^ (m + 2)) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hψ.continuous.norm.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hψ.continuous_fderiv one_ne_zero).norm.continuousOn
  refine ⟨max M₀ 0 + max M₁ 0, by positivity, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hu : z⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv]; exact inv_le_one_of_one_le₀ hz
  have b0 : ‖ψ z⁻¹‖ ≤ max M₀ 0 + max M₁ 0 := by
    have := hM₀ _ hu; rw [norm_norm] at this
    linarith [le_max_left M₀ 0, le_max_right M₁ 0]
  have b1 : ‖fderiv ℝ ψ z⁻¹‖ ≤ max M₀ 0 + max M₁ 0 := by
    have := hM₁ _ hu; rw [norm_norm] at this
    linarith [le_max_left M₁ 0, le_max_right M₀ 0]
  set C := max M₀ 0 + max M₁ 0
  have hC : 0 ≤ C := by positivity
  constructor
  · rw [norm_mul, norm_pow, norm_inv, inv_pow, ← div_eq_mul_inv]
    gcongr
  · rw [(hasFDerivAt_inv_pow hz0 (hψ.differentiable one_ne_zero _) m).fderiv]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖ψ z⁻¹ • (((m : ℂ) * z⁻¹ ^ (m - 1) * -(z ^ 2)⁻¹) • (1 : ℂ →L[ℝ] ℂ))‖ ≤
        C * (m / ‖z‖ ^ (m + 1)) := by
      refine (norm_smul_le (ψ z⁻¹)
        (((m : ℂ) * z⁻¹ ^ (m - 1) * -(z ^ 2)⁻¹) • (1 : ℂ →L[ℝ] ℂ))).trans ?_
      refine (mul_le_mul b0 (norm_smul_one_le _) (norm_nonneg _) hC).trans ?_
      apply mul_le_mul_of_nonneg_left _ hC
      rw [norm_mul, norm_mul, norm_neg, norm_inv, norm_pow, norm_pow, norm_inv, Complex.norm_natCast]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; simp
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        simp only [Nat.add_sub_cancel, inv_pow]
        rw [div_eq_mul_inv, mul_assoc]
        apply le_of_eq
        congr 1
        rw [← mul_inv, ← pow_add]
    have t2 : ‖z⁻¹ ^ m • (fderiv ℝ ψ z⁻¹).comp ((-(z ^ 2)⁻¹) • (1 : ℂ →L[ℝ] ℂ))‖ ≤
        C * (1 / ‖z‖ ^ (m + 2)) := by
      refine (norm_smul_le _ _).trans ?_
      have hc : ‖(fderiv ℝ ψ z⁻¹).comp ((-(z ^ 2)⁻¹) • (1 : ℂ →L[ℝ] ℂ))‖ ≤ C * (‖z‖ ^ 2)⁻¹ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        refine mul_le_mul b1 ((norm_smul_one_le _).trans ?_) (norm_nonneg _) hC
        rw [norm_neg, norm_inv, norm_pow]
      calc ‖z⁻¹ ^ m‖ * ‖(fderiv ℝ ψ z⁻¹).comp ((-(z ^ 2)⁻¹) • (1 : ℂ →L[ℝ] ℂ))‖
          ≤ ‖z⁻¹ ^ m‖ * (C * (‖z‖ ^ 2)⁻¹) := by gcongr
        _ = C * (1 / ‖z‖ ^ (m + 2)) := by
          rw [norm_pow, norm_inv, pow_add, inv_pow]; field_simp
    calc _ ≤ C * (m / ‖z‖ ^ (m + 1)) + C * (1 / ‖z‖ ^ (m + 2)) := add_le_add t1 t2
      _ = _ := by ring

end ArithCoh.Archimedean.AtlasPort.PaperJ.P1Spectrum
