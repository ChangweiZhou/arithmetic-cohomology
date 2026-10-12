module

public import RequestProject.Archimedean.WentworthRadialBoundaryCutoffLocality

set_option autoImplicit false

/-! Literal partial derivatives and a uniform gradient bound for the smooth
half-collar cutoff tests. The potentially singular normal term is controlled
by the independently proved boundary-vanishing cancellation. -/

@[expose] public noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ArithCoh.Archimedean.WentworthCollar

private theorem radial_transition_differentiable (b ε : ℝ) :
    Differentiable ℝ (fun p : Plane => Real.smoothTransition ((p.1 - b) / ε)) :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_fst.sub contDiff_const).div_const ε) :
      ContDiff ℝ ∞ _).differentiable (by simp)

private theorem dx_radial_transition (b ε t θ : ℝ) :
    dx (fun p : Plane => Real.smoothTransition ((p.1 - b) / ε)) (t, θ) =
      deriv Real.smoothTransition ((t - b) / ε) / ε := by
  rw [dx_eq_deriv_slice (radial_transition_differentiable b ε)]
  have hi : HasDerivAt (fun x : ℝ => (x - b) / ε) (1 / ε) t := by
    simpa only [one_div] using ((hasDerivAt_id t).sub_const b).div_const ε
  have ho := ((Real.smoothTransition.contDiff (n := 1)).differentiable
    one_ne_zero ((t - b) / ε)).hasDerivAt
  have h := ho.comp t hi
  change deriv (Real.smoothTransition ∘ (fun x : ℝ => (x - b) / ε)) t = _
  rw [h.deriv]
  ring

private theorem dy_radial_transition (b ε t θ : ℝ) :
    dy (fun p : Plane => Real.smoothTransition ((p.1 - b) / ε)) (t, θ) = 0 := by
  rw [dy_eq_deriv_slice (radial_transition_differentiable b ε)]
  exact deriv_const θ (Real.smoothTransition ((t - b) / ε))

/-- Actual normal derivative, including the singular-looking strip term. -/
theorem dx_radialBoundaryCutoffTest (b ε t θ : ℝ) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    dx (radialBoundaryCutoffTest b ε φ) (t, θ) =
      (deriv Real.smoothTransition ((t - b) / ε) / ε) *
        radialOddTest b φ (t, θ) +
      Real.smoothTransition ((t - b) / ε) * dx (radialOddTest b φ) (t, θ) := by
  change dx (fun p : Plane => Real.smoothTransition ((p.1 - b) / ε) *
    radialOddTest b φ p) (t, θ) = _
  rw [dx_mul (radial_transition_differentiable b ε)
    ((radialOddTest_contDiff b hφ).differentiable (by simp)), dx_radial_transition]

/-- Actual tangential derivative has no singular strip term. -/
theorem dy_radialBoundaryCutoffTest (b ε t θ : ℝ) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    dy (radialBoundaryCutoffTest b ε φ) (t, θ) =
      Real.smoothTransition ((t - b) / ε) * dy (radialOddTest b φ) (t, θ) := by
  change dy (fun p : Plane => Real.smoothTransition ((p.1 - b) / ε) *
    radialOddTest b φ p) (t, θ) = _
  rw [dy_mul (radial_transition_differentiable b ε)
    ((radialOddTest_contDiff b hφ).differentiable (by simp)), dy_radial_transition,
    zero_mul, zero_add]

/-- One bound controls BOTH literal first partials of every positive-width
cutoff of a fixed compact smooth test. No gradient bound is an input. -/
theorem radialBoundaryCutoffTest_exists_uniform_gradient_bound (b : ℝ)
    {φ : Plane → ℝ} (hCompact : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ t θ : ℝ,
      ‖dx (radialBoundaryCutoffTest b ε φ) (t, θ)‖ ≤ B ∧
      ‖dy (radialBoundaryCutoffTest b ε φ) (t, θ)‖ ≤ B := by
  let ψ := radialOddTest b φ
  have hψ : ContDiff ℝ ∞ ψ := radialOddTest_contDiff b hφ
  have hcψ : HasCompactSupport ψ := radialOddTest_hasCompactSupport b hCompact
  obtain ⟨N, hN⟩ := (hcψ.fderiv ℝ).exists_bound_of_continuous
    (hψ.continuous_fderiv (by simp))
  let N' := max N 0
  have hN' : 0 ≤ N' := le_max_right _ _
  have hd (p : Plane) (v : Plane) (hv : ‖v‖ = 1) :
      ‖fderiv ℝ ψ p v‖ ≤ N' := by
    calc
      ‖fderiv ℝ ψ p v‖ ≤ ‖fderiv ℝ ψ p‖ * ‖v‖ :=
        (fderiv ℝ ψ p).le_opNorm v
      _ = ‖fderiv ℝ ψ p‖ := by rw [hv, mul_one]
      _ ≤ N' := (hN p).trans (le_max_left _ _)
  have hx (p : Plane) : ‖dx ψ p‖ ≤ N' :=
    hd p (1, 0) (by simp)
  have hy (p : Plane) : ‖dy ψ p‖ ≤ N' :=
    hd p (0, 1) (by simp)
  obtain ⟨M, hM, hError⟩ := radialOddTest_exists_uniform_cutoff_error_bound b hCompact hφ
  refine ⟨M + N', add_nonneg hM hN', ?_⟩
  intro ε hε t θ
  have hχ : ‖Real.smoothTransition ((t - b) / ε)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hxmul : ‖Real.smoothTransition ((t - b) / ε) * dx ψ (t, θ)‖ ≤ N' := by
    rw [norm_mul]
    exact (mul_le_mul hχ (hx _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hymul : ‖Real.smoothTransition ((t - b) / ε) * dy ψ (t, θ)‖ ≤ N' := by
    rw [norm_mul]
    exact (mul_le_mul hχ (hy _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  constructor
  · rw [dx_radialBoundaryCutoffTest b ε t θ hφ]
    exact (norm_add_le _ _).trans (add_le_add (hError ε hε t θ) hxmul)
  · rw [dy_radialBoundaryCutoffTest b ε t θ hφ]
    exact hymul.trans (le_add_of_nonneg_left hM)

end ArithCoh.Archimedean.WentworthCollar
end
