module

public import RequestProject.Analysis.PlanarElliptic.ConvolutionLaplacian
public import RequestProject.Analysis.PlanarElliptic.RadialMeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A local `C⁰` estimate for the planar Laplacian

For a `C²` function `t : ℂ → ℝ` with `|Δt| ≤ M` on `closedBall a R`:

* `abs_circleAverage_sub_le`: `|⨍_{|z-x|=s} t - t(x)| ≤ M s²` whenever `closedBall x ρ` carries
  the bound and `0 ≤ s ≤ ρ` (Gauss mean value formula with remainder);
* `abs_le_ball_average_add`: `|t(x)| ≤ (π ρ²)⁻¹ ∫_{B(x,ρ)} |t| + M ρ² / 2`;
* `abs_le_of_laplacian_bound` (**the planar `C⁰` estimate**): for `x ∈ ball a (R/2)`,
  `|t(x)| ≤ 4 / (π R²) · ‖t‖_{L¹(B(a,R))} + M R² / 8`.

The proof is elementary: with `m(r) = ∫₀^{2π} t(x + r e^{iθ}) dθ` and
`P(r) = ∫₀^{2π} dt(x + r e^{iθ}) e^{iθ} dθ`, one has `m' = P` and `(r P)' = r ∫₀^{2π} Δt`; the
latter combines `d/dr` with the angular identity `∫₀^{2π} ∂_θ (dt · i e^{iθ}) = 0` and the
rotation invariance `B(e,e) + B(ie,ie) = B(1,1) + B(i,i)` of the trace. Integrating twice gives
the circle estimate, and polar coordinates give the disc estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Real ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff

namespace ArithCoh.PlanarElliptic

/-- The unit vector `e^{iθ}`. -/
def unitVec (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

theorem unitVec_eq (θ : ℝ) :
    unitVec θ = (cos θ) • (1 : ℂ) + (sin θ) • Complex.I := by
  rw [unitVec, Complex.exp_mul_I, Complex.real_smul, Complex.real_smul, mul_one,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem I_mul_unitVec (θ : ℝ) :
    Complex.I * unitVec θ = (-sin θ) • (1 : ℂ) + (cos θ) • Complex.I := by
  rw [unitVec_eq]
  apply Complex.ext <;> simp

theorem hasDerivAt_unitVec (θ : ℝ) : HasDerivAt unitVec (Complex.I * unitVec θ) θ := by
  have h := ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp
  convert h using 1
  simp [unitVec, mul_comm]

theorem continuous_unitVec : Continuous unitVec := by
  unfold unitVec; fun_prop

theorem norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem unitVec_two_pi : unitVec (2 * π) = unitVec 0 := by
  simp only [unitVec, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  push_cast
  exact Complex.exp_two_pi_mul_I

/-- Rotation invariance of the trace of a bilinear form on `ℂ = ℝ²`. -/
theorem bilin_unitVec_sum (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (θ : ℝ) :
    B (unitVec θ) (unitVec θ) + B (Complex.I * unitVec θ) (Complex.I * unitVec θ) =
      B 1 1 + B Complex.I Complex.I := by
  rw [I_mul_unitVec, unitVec_eq]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  have h := sin_sq_add_cos_sq θ
  linear_combination (B 1 1 + B Complex.I Complex.I) * h

theorem laplacian_eq_bilin (t : ℂ → ℝ) (y : ℂ) :
    Laplacian.laplacian t y =
      fderiv ℝ (fderiv ℝ t) y 1 1 + fderiv ℝ (fderiv ℝ t) y Complex.I Complex.I := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_complexPlane t) y, iteratedFDeriv_two_apply,
    iteratedFDeriv_two_apply]
  simp

/-- Differentiation under an interval integral, for jointly continuous integrands. -/
theorem hasDerivAt_intervalIntegral_param {Φ Φ' : ℝ → ℝ → ℝ}
    (hΦ : Continuous (Function.uncurry Φ)) (hΦ' : Continuous (Function.uncurry Φ'))
    (hd : ∀ r θ, HasDerivAt (fun r => Φ r θ) (Φ' r θ) r) (a b r₀ : ℝ) :
    HasDerivAt (fun r => ∫ θ in a..b, Φ r θ) (∫ θ in a..b, Φ' r₀ θ) r₀ := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r₀ 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
    hΦ'.continuousOn
  have hsec : ∀ (f : ℝ → ℝ → ℝ), Continuous (Function.uncurry f) → ∀ r,
      Continuous fun θ => f r θ := fun f hf r =>
    hf.comp (continuous_const.prodMk continuous_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) (ball_mem_nhds r₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun r => (hsec Φ hΦ r).aestronglyMeasurable
  · exact (hsec Φ hΦ r₀).intervalIntegrable _ _
  · exact (hsec Φ' hΦ' r₀).aestronglyMeasurable
  · exact Eventually.of_forall fun θ hθ r hr =>
      hC (r, θ) ⟨ball_subset_closedBall hr, uIoc_subset_uIcc hθ⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun θ _ r _ => hd r θ

section Circle

variable {t : ℂ → ℝ} (ht : ContDiff ℝ 2 t) (x : ℂ)

/-- `m(r) = ∫₀^{2π} t(x + r e^{iθ}) dθ`. -/
def circleInt (t : ℂ → ℝ) (x : ℂ) (r : ℝ) : ℝ := ∫ θ in (0)..(2 * π), t (x + r * unitVec θ)

/-- `P(r) = ∫₀^{2π} dt(x + r e^{iθ}) e^{iθ} dθ`. -/
def circleRadialInt (t : ℂ → ℝ) (x : ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (0)..(2 * π), fderiv ℝ t (x + r * unitVec θ) (unitVec θ)

/-- `Q(r) = ∫₀^{2π} d²t(x + r e^{iθ}) (e^{iθ}, e^{iθ}) dθ`. -/
def circleRadialInt2 (t : ℂ → ℝ) (x : ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (0)..(2 * π), fderiv ℝ (fderiv ℝ t) (x + r * unitVec θ) (unitVec θ) (unitVec θ)

/-- `S(r) = ∫₀^{2π} d²t(x + r e^{iθ}) (i e^{iθ}, i e^{iθ}) dθ`. -/
def circleAngularInt2 (t : ℂ → ℝ) (x : ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (0)..(2 * π), fderiv ℝ (fderiv ℝ t) (x + r * unitVec θ)
    (Complex.I * unitVec θ) (Complex.I * unitVec θ)

/-- `A(r) = ∫₀^{2π} Δt(x + r e^{iθ}) dθ`. -/
def circleLaplacianInt (t : ℂ → ℝ) (x : ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (0)..(2 * π), Laplacian.laplacian t (x + r * unitVec θ)

theorem continuous_circlePoint : Continuous fun p : ℝ × ℝ => x + (p.1 : ℂ) * unitVec p.2 :=
  continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
    (continuous_unitVec.comp continuous_snd))

theorem hasDerivAt_circlePoint_radius (r θ : ℝ) :
    HasDerivAt (fun r : ℝ => x + (r : ℂ) * unitVec θ) (unitVec θ) r := by
  have h := ((hasDerivAt_id r).ofReal_comp.mul_const (unitVec θ)).const_add x
  simpa using h

theorem hasDerivAt_circlePoint_angle (r θ : ℝ) :
    HasDerivAt (fun θ : ℝ => x + (r : ℂ) * unitVec θ)
      ((r : ℝ) • (Complex.I * unitVec θ)) θ := by
  have h := ((hasDerivAt_unitVec θ).const_mul (r : ℂ)).const_add x
  simpa [Complex.real_smul] using h

include ht

theorem fderiv_continuous_of_C2 : Continuous (fderiv ℝ t) :=
  ht.continuous_fderiv (by norm_num)

theorem fderiv_differentiable_of_C2 : Differentiable ℝ (fderiv ℝ t) :=
  (ht.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

theorem fderiv2_continuous_of_C2 : Continuous (fderiv ℝ (fderiv ℝ t)) :=
  (ht.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)

theorem hasDerivAt_circleInt (r : ℝ) :
    HasDerivAt (circleInt t x) (circleRadialInt t x r) r := by
  refine hasDerivAt_intervalIntegral_param (Φ := fun r θ => t (x + r * unitVec θ))
    (Φ' := fun r θ => fderiv ℝ t (x + r * unitVec θ) (unitVec θ)) ?_ ?_ ?_ 0 (2 * π) r
  · exact ht.continuous.comp (continuous_circlePoint x)
  · exact ((fderiv_continuous_of_C2 ht).comp (continuous_circlePoint x)).clm_apply
      (continuous_unitVec.comp continuous_snd)
  · intro r θ
    exact ((ht.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_circlePoint_radius x r θ)

theorem hasDerivAt_circleRadialInt (r : ℝ) :
    HasDerivAt (circleRadialInt t x) (circleRadialInt2 t x r) r := by
  refine hasDerivAt_intervalIntegral_param
    (Φ := fun r θ => fderiv ℝ t (x + r * unitVec θ) (unitVec θ))
    (Φ' := fun r θ => fderiv ℝ (fderiv ℝ t) (x + r * unitVec θ) (unitVec θ) (unitVec θ))
    ?_ ?_ ?_ 0 (2 * π) r
  · exact ((fderiv_continuous_of_C2 ht).comp (continuous_circlePoint x)).clm_apply
      (continuous_unitVec.comp continuous_snd)
  · exact (((fderiv2_continuous_of_C2 ht).comp (continuous_circlePoint x)).clm_apply
      (continuous_unitVec.comp continuous_snd)).clm_apply (continuous_unitVec.comp continuous_snd)
  · intro r θ
    have hc := ((fderiv_differentiable_of_C2 ht) _).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_circlePoint_radius x r θ)
    exact (hc.clm_apply (hasDerivAt_const r (unitVec θ))).congr_deriv (by simp)

/-- The angular identity `r S(r) = P(r)`. -/
theorem circleAngular_identity (r : ℝ) :
    r * circleAngularInt2 t x r = circleRadialInt t x r := by
  set D2 := fderiv ℝ (fderiv ℝ t)
  set Φ : ℝ → ℝ := fun θ => fderiv ℝ t (x + r * unitVec θ) (Complex.I * unitVec θ)
  set Φ' : ℝ → ℝ := fun θ => r * D2 (x + r * unitVec θ) (Complex.I * unitVec θ)
      (Complex.I * unitVec θ) - fderiv ℝ t (x + r * unitVec θ) (unitVec θ)
  have hΦ : ∀ θ, HasDerivAt Φ (Φ' θ) θ := by
    intro θ
    have hc := ((fderiv_differentiable_of_C2 ht) _).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_circlePoint_angle x r θ)
    refine (hc.clm_apply ((hasDerivAt_unitVec θ).const_mul Complex.I)).congr_deriv ?_
    have hII : Complex.I * (Complex.I * unitVec θ) = -unitVec θ := by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    simp only [Φ', D2, map_smul, smul_apply, smul_eq_mul, hII, map_neg, Function.comp_apply]
    ring
  have hΦ'c : Continuous Φ' := by
    have hp : Continuous fun θ : ℝ => x + (r : ℂ) * unitVec θ :=
      (continuous_circlePoint x).comp (continuous_const.prodMk continuous_id)
    exact (continuous_const.mul ((((fderiv2_continuous_of_C2 ht).comp hp).clm_apply
      (continuous_const.mul continuous_unitVec)).clm_apply
        (continuous_const.mul continuous_unitVec))).sub
      (((fderiv_continuous_of_C2 ht).comp hp).clm_apply continuous_unitVec)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hΦ θ)
    (hΦ'c.intervalIntegrable 0 (2 * π))
  have hper : Φ (2 * π) = Φ 0 := by simp only [Φ, unitVec_two_pi]
  rw [hper, sub_self] at hFTC
  have hp : Continuous fun θ : ℝ => x + (r : ℂ) * unitVec θ :=
    (continuous_circlePoint x).comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul] at hFTC
  · rw [circleAngularInt2, circleRadialInt]
    linarith
  · exact (continuous_const.mul ((((fderiv2_continuous_of_C2 ht).comp hp).clm_apply
      (continuous_const.mul continuous_unitVec)).clm_apply
        (continuous_const.mul continuous_unitVec))).intervalIntegrable _ _
  · exact (((fderiv_continuous_of_C2 ht).comp hp).clm_apply
      continuous_unitVec).intervalIntegrable _ _

theorem circleLaplacian_split (r : ℝ) :
    circleLaplacianInt t x r = circleRadialInt2 t x r + circleAngularInt2 t x r := by
  have hp : Continuous fun θ : ℝ => x + (r : ℂ) * unitVec θ :=
    (continuous_circlePoint x).comp (continuous_const.prodMk continuous_id)
  have hc : ∀ v : ℝ → ℂ, Continuous v → Continuous fun θ =>
      fderiv ℝ (fderiv ℝ t) (x + r * unitVec θ) (v θ) (v θ) := fun v hv =>
    (((fderiv2_continuous_of_C2 ht).comp hp).clm_apply hv).clm_apply hv
  rw [circleRadialInt2, circleAngularInt2, ← intervalIntegral.integral_add
    ((hc _ continuous_unitVec).intervalIntegrable _ _)
    ((hc (fun θ => Complex.I * unitVec θ)
      (continuous_const.mul continuous_unitVec)).intervalIntegrable _ _)]
  unfold circleLaplacianInt
  congr 1
  funext θ
  rw [laplacian_eq_bilin, bilin_unitVec_sum]

theorem hasDerivAt_radius_mul_radial (r : ℝ) :
    HasDerivAt (fun r => r * circleRadialInt t x r) (r * circleLaplacianInt t x r) r := by
  have h := (hasDerivAt_id r).mul (hasDerivAt_circleRadialInt ht x r)
  refine h.congr_deriv ?_
  rw [circleLaplacian_split ht, mul_add, circleAngular_identity ht]
  simp only [id, one_mul]
  ring

theorem circleRadialInt_zero : circleRadialInt t x 0 = 0 := by
  have := circleAngular_identity ht x 0
  rw [zero_mul] at this
  exact this.symm

variable {ρ M : ℝ}

omit ht in
theorem abs_circleLaplacianInt_le (hM : ∀ z ∈ closedBall x ρ, |Laplacian.laplacian t z| ≤ M)
    {r : ℝ} (hr0 : 0 ≤ r) (hrρ : r ≤ ρ) :
    |circleLaplacianInt t x r| ≤ M * (2 * π) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2 * π) (C := M)
    (f := fun θ => Laplacian.laplacian t (x + r * unitVec θ)) ?_
  · rw [abs_of_nonneg (by linarith [pi_pos] : (0 : ℝ) ≤ 2 * π - 0), sub_zero] at h
    exact h
  · intro θ _
    rw [Real.norm_eq_abs]
    apply hM
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_unitVec, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hrρ

theorem abs_circleRadialInt_le (hM : ∀ z ∈ closedBall x ρ, |Laplacian.laplacian t z| ≤ M)
    {s : ℝ} (hs0 : 0 ≤ s) (hsρ : s ≤ ρ) :
    |circleRadialInt t x s| ≤ M * (2 * π) * s := by
  have hg := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun r => r * circleRadialInt t x r) (a := 0) (b := s) (C := M * (2 * π) * s)
    (fun r _ => (hasDerivAt_radius_mul_radial ht x r).hasDerivWithinAt) ?_ s
    ⟨hs0, le_rfl⟩
  · simp only [zero_mul, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0] at hg
    rcases hs0.lt_or_eq with hs | hs
    · have h' : s * |circleRadialInt t x s| ≤ s * (M * (2 * π) * s) := by linarith [hg]
      exact le_of_mul_le_mul_left h' hs
    · subst hs
      rw [circleRadialInt_zero ht, abs_zero, mul_zero]
  · intro r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr.1]
    have h1 := abs_circleLaplacianInt_le x hM hr.1 (hr.2.le.trans hsρ)
    have hM0 : 0 ≤ M * (2 * π) := (abs_nonneg _).trans h1
    calc r * |circleLaplacianInt t x r| ≤ r * (M * (2 * π)) :=
          mul_le_mul_of_nonneg_left h1 hr.1
      _ ≤ s * (M * (2 * π)) := mul_le_mul_of_nonneg_right hr.2.le hM0
      _ = M * (2 * π) * s := by ring

omit ht in
theorem circleInt_zero : circleInt t x 0 = 2 * π * t x := by
  simp [circleInt]

theorem abs_circleInt_sub_le (hM : ∀ z ∈ closedBall x ρ, |Laplacian.laplacian t z| ≤ M)
    {s : ℝ} (hs0 : 0 ≤ s) (hsρ : s ≤ ρ) :
    |circleInt t x s - 2 * π * t x| ≤ M * (2 * π) * s ^ 2 := by
  have hg := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := circleInt t x) (a := 0) (b := s) (C := M * (2 * π) * s)
    (fun r _ => (hasDerivAt_circleInt ht x r).hasDerivWithinAt) ?_ s ⟨hs0, le_rfl⟩
  · rw [circleInt_zero, Real.norm_eq_abs, sub_zero] at hg
    calc _ ≤ M * (2 * π) * s * s := hg
      _ = _ := by ring
  · intro r hr
    rw [Real.norm_eq_abs]
    have h1 := abs_circleRadialInt_le ht x hM hr.1 (hr.2.le.trans hsρ)
    have hM0 : 0 ≤ M * (2 * π) := (abs_nonneg _).trans
      (abs_circleLaplacianInt_le x hM le_rfl (hr.1.trans (hr.2.le.trans hsρ)))
    calc |circleRadialInt t x r| ≤ M * (2 * π) * r := h1
      _ ≤ M * (2 * π) * s := mul_le_mul_of_nonneg_left hr.2.le hM0

/-- **Gauss mean value formula with remainder.** -/
theorem abs_circleAverage_sub_le (hM : ∀ z ∈ closedBall x ρ, |Laplacian.laplacian t z| ≤ M)
    {s : ℝ} (hs0 : 0 ≤ s) (hsρ : s ≤ ρ) :
    |circleAverage t x s - t x| ≤ M * s ^ 2 := by
  have h := abs_circleInt_sub_le ht x hM hs0 hsρ
  have hc : circleAverage t x s = (2 * π)⁻¹ * circleInt t x s := by
    rw [circleAverage_def, smul_eq_mul]
    rfl
  have hpi : 0 < 2 * π := by positivity
  rw [hc]
  have : (2 * π)⁻¹ * circleInt t x s - t x = (2 * π)⁻¹ * (circleInt t x s - 2 * π * t x) := by
    field_simp
  rw [this, abs_mul, abs_of_pos (inv_pos.mpr hpi)]
  calc (2 * π)⁻¹ * |circleInt t x s - 2 * π * t x| ≤ (2 * π)⁻¹ * (M * (2 * π) * s ^ 2) :=
        mul_le_mul_of_nonneg_left h (inv_pos.mpr hpi).le
    _ = M * s ^ 2 := by field_simp

end Circle

section Disc

/-- Integration over a disc in polar coordinates. -/
theorem setIntegral_ball_polar {F : ℂ → ℝ} (hF : Continuous F) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ s in ball (0 : ℂ) ρ, F s = ∫ r in (0)..ρ, r * ∫ θ in (-π)..π, F (circleMap 0 r θ) := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  set H : ℝ × ℝ → ℝ := fun p => p.1 * F (circleMap 0 p.1 p.2) with hHdef
  have hEq : EqOn (fun p : ℝ × ℝ => p.1 • (ball (0 : ℂ) ρ).indicator F
      (Complex.polarCoord.symm p)) ((Ioo 0 ρ ×ˢ univ).indicator H) polarCoord.target := by
    intro p hp
    beta_reduce
    have hp1 : 0 < p.1 := hp.1
    by_cases h : p.1 < ρ
    · have hm : Complex.polarCoord.symm p ∈ ball (0 : ℂ) ρ := by
        rw [mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp1]
        exact h
      rw [indicator_of_mem hm, indicator_of_mem (show p ∈ Ioo 0 ρ ×ˢ univ from
        ⟨⟨hp1, h⟩, mem_univ _⟩), polarCoord_symm_eq_circleMap, smul_eq_mul]
    · have hm : Complex.polarCoord.symm p ∉ ball (0 : ℂ) ρ := by
        rw [mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp1]
        exact h
      rw [indicator_of_notMem hm, indicator_of_notMem (fun h' => h h'.1.2), smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hEq,
    setIntegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
  have hset : polarCoord.target ∩ (Ioo 0 ρ ×ˢ univ) = Ioo 0 ρ ×ˢ Ioo (-π) π := by
    rw [polarCoord_target]
    ext p
    simp only [mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo, mem_univ, and_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h3, h4⟩, h2⟩
    · rintro ⟨⟨h3, h4⟩, h2⟩; exact ⟨⟨h3, h2⟩, h3, h4⟩
  have hHc : Continuous H :=
    continuous_fst.mul (hF.comp continuous_circleMap_zero_prod)
  have hint : IntegrableOn H (Ioo 0 ρ ×ˢ Ioo (-π) π) :=
    (hHc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [hset, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod H
    (by rw [Measure.prod_restrict]; exact hint), intervalIntegral.integral_of_le hρ,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  funext r
  simp only [hHdef]
  rw [integral_const_mul, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_Ioc_eq_integral_Ioo]

theorem setIntegral_ball_translate (f : ℂ → ℝ) (x : ℂ) (ρ : ℝ) :
    ∫ s in ball (0 : ℂ) ρ, f (x + s) = ∫ y in ball x ρ, f y := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self (fun y => (ball x ρ).indicator f y) x]
  congr 1
  funext s
  simp only [indicator, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]

variable {t : ℂ → ℝ} (ht : ContDiff ℝ 2 t)
include ht

theorem integral_circle_sub (x : ℂ) (r : ℝ) :
    ∫ θ in (-π)..π, (t (x + circleMap 0 r θ) - t x) =
      2 * π * (circleAverage t x r - t x) := by
  have hcm : ∀ θ, x + circleMap 0 r θ = circleMap x r θ := fun θ => by simp [circleMap]
  simp only [hcm]
  have h1 : IntervalIntegrable (fun θ => t (circleMap x r θ)) volume (-π) π :=
    (ht.continuous.comp (continuous_circleMap x r)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (f := fun θ => t (circleMap x r θ)) (g := fun _ => t x) h1
    intervalIntegrable_const, integral_circleMap_neg_pi_pi, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

/-- **Disc mean value inequality.** -/
theorem abs_le_ball_average_add {x : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hM : ∀ z ∈ closedBall x ρ, |Laplacian.laplacian t z| ≤ M) :
    |t x| ≤ (π * ρ ^ 2)⁻¹ * (∫ z in ball x ρ, |t z|) + M * ρ ^ 2 / 2 := by
  have hF : Continuous fun s => t (x + s) - t x :=
    (ht.continuous.comp (continuous_const.add continuous_id)).sub continuous_const
  have hpol := setIntegral_ball_polar hF hρ.le
  simp only [integral_circle_sub ht] at hpol
  -- the polar integral is small
  have hsmall : |∫ r in (0)..ρ, r * (2 * π * (circleAverage t x r - t x))| ≤
      π * M * ρ ^ 4 / 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := ρ)
      (f := fun r => r * (2 * π * (circleAverage t x r - t x)))
      (g := fun r => 2 * π * M * r ^ 3) (μ := volume) hρ.le ?_
      ((by fun_prop : Continuous fun r : ℝ => 2 * π * M * r ^ 3).intervalIntegrable _ _)
    · rw [Real.norm_eq_abs] at h
      refine h.trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const_mul, integral_pow]
      ring
    · filter_upwards with r hr
      have hr0 : 0 ≤ r := hr.1.le
      have hc := abs_circleAverage_sub_le ht x hM hr0 hr.2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hr0,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      calc r * (2 * π * |circleAverage t x r - t x|) ≤ r * (2 * π * (M * r ^ 2)) := by
            gcongr
        _ = 2 * π * M * r ^ 3 := by ring
  -- the constant part
  have hconst : ∫ s in ball (0 : ℂ) ρ, t x = π * ρ ^ 2 * t x := by
    rw [setIntegral_ball_polar continuous_const hρ.le]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  have htI : IntegrableOn (fun s => t (x + s)) (ball (0 : ℂ) ρ) :=
    ((ht.continuous.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 ρ)).mono_set ball_subset_closedBall
  have hsplit : ∫ s in ball (0 : ℂ) ρ, (t (x + s) - t x) =
      (∫ y in ball x ρ, t y) - π * ρ ^ 2 * t x := by
    rw [integral_sub htI (integrableOn_const (measure_ball_lt_top).ne),
      setIntegral_ball_translate, hconst]
  rw [hsplit] at hpol
  rw [← hpol] at hsmall
  have habs : |∫ y in ball x ρ, t y| ≤ ∫ y in ball x ρ, |t y| := abs_integral_le_integral_abs
  have hρ2 : 0 < π * ρ ^ 2 := by positivity
  have hmain : π * ρ ^ 2 * |t x| ≤ (∫ y in ball x ρ, |t y|) + π * M * ρ ^ 4 / 2 := by
    have h1 : |π * ρ ^ 2 * t x| ≤ |∫ y in ball x ρ, t y| +
        |(∫ y in ball x ρ, t y) - π * ρ ^ 2 * t x| := by
      have := abs_sub (∫ y in ball x ρ, t y) ((∫ y in ball x ρ, t y) - π * ρ ^ 2 * t x)
      rwa [sub_sub_cancel] at this
    rw [abs_mul, abs_of_pos hρ2] at h1
    linarith
  rw [← sub_nonneg]
  have key : (π * ρ ^ 2)⁻¹ * (∫ z in ball x ρ, |t z|) + M * ρ ^ 2 / 2 - |t x| =
      (π * ρ ^ 2)⁻¹ * ((∫ y in ball x ρ, |t y|) + π * M * ρ ^ 4 / 2 - π * ρ ^ 2 * |t x|) := by
    field_simp
  rw [key]
  exact mul_nonneg (inv_pos.mpr hρ2).le (by linarith)

/-- **Planar `C⁰` estimate.** If `t` is `C²` and `|Δt| ≤ M` on `closedBall a R`, then on the half
disc `|t| ≤ 4 / (π R²) · ∫_{B(a,R)} |t| + M R² / 8`. -/
theorem abs_le_of_laplacian_bound {a : ℂ} {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z ∈ closedBall a R, |Laplacian.laplacian t z| ≤ M) {x : ℂ}
    (hx : x ∈ ball a (R / 2)) :
    |t x| ≤ 4 / (π * R ^ 2) * (∫ z in ball a R, |t z|) + M * R ^ 2 / 8 := by
  have hxa : dist x a < R / 2 := hx
  have hsub : closedBall x (R / 2) ⊆ closedBall a R :=
    closedBall_subset_closedBall' (by linarith)
  have h := abs_le_ball_average_add ht (x := x) (by positivity : 0 < R / 2)
    (fun z hz => hM z (hsub hz))
  have hint : IntegrableOn (fun z => |t z|) (ball a R) :=
    (ht.continuous.abs.continuousOn.integrableOn_compact (isCompact_closedBall a R)).mono_set
      ball_subset_closedBall
  have hmono : ∫ z in ball x (R / 2), |t z| ≤ ∫ z in ball a R, |t z| :=
    setIntegral_mono_set hint (Eventually.of_forall fun z => abs_nonneg _)
      (ball_subset_ball' (by linarith)).eventuallyLE
  have hc : (π * (R / 2) ^ 2)⁻¹ = 4 / (π * R ^ 2) := by field_simp; ring
  rw [hc] at h
  have h4 : 0 ≤ 4 / (π * R ^ 2) := by positivity
  calc |t x| ≤ 4 / (π * R ^ 2) * (∫ z in ball x (R / 2), |t z|) + M * (R / 2) ^ 2 / 2 := h
    _ ≤ 4 / (π * R ^ 2) * (∫ z in ball a R, |t z|) + M * R ^ 2 / 8 := by
      have : M * (R / 2) ^ 2 / 2 = M * R ^ 2 / 8 := by ring
      rw [this]
      gcongr

end Disc

end ArithCoh.PlanarElliptic
