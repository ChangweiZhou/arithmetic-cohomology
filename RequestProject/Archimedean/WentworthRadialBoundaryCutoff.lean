module

public import RequestProject.Archimedean.WentworthRadialOddTests
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false

/-!
The genuine smooth transition has a globally bounded derivative. Combining
this with first-order vanishing of an actual antisymmetric test removes the
ε⁻¹ singularity in the thin-strip cutoff derivative. The bound is derived
for the literal test and transition; no uniform Sobolev estimate is supplied.
-/

@[expose] public noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ArithCoh.Archimedean.WentworthCollar

private theorem transition_deriv_zero_lt {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  rw [he.deriv_eq, deriv_const]

private theorem transition_deriv_zero_gt {x : ℝ} (hx : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  rw [he.deriv_eq, deriv_const]

/-- An actual global derivative bound for the fixed smooth transition. -/
theorem smoothTransition_exists_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖deriv Real.smoothTransition x‖ ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx0 : x < 0
  · rw [transition_deriv_zero_lt hx0, norm_zero]
    exact le_max_right _ _
  by_cases hx1 : 1 < x
  · rw [transition_deriv_zero_gt hx1, norm_zero]
    exact le_max_right _ _
  exact (hM x ⟨le_of_not_gt hx0, le_of_not_gt hx1⟩).trans (le_max_left _ _)

/-- The literal smooth cutoff used to restrict an odd test to the exterior
half-collar. For ε>0 it vanishes on the closed inner half-plane. -/
def radialBoundaryCutoffTest (b ε : ℝ) (φ : Plane → ℝ) (p : Plane) : ℝ :=
  Real.smoothTransition ((p.1 - b) / ε) * radialOddTest b φ p

theorem radialBoundaryCutoffTest_contDiff (b ε : ℝ) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (radialBoundaryCutoffTest b ε φ) := by
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_fst.sub contDiff_const).div_const ε)).mul
      (radialOddTest_contDiff b hφ)

theorem radialBoundaryCutoffTest_hasCompactSupport (b ε : ℝ) {φ : Plane → ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (radialBoundaryCutoffTest b ε φ) :=
  (radialOddTest_hasCompactSupport b hφ).mul_left

theorem radialBoundaryCutoffTest_zero_of_le (b ε : ℝ) (hε : 0 < ε)
    (φ : Plane → ℝ) (p : Plane) (hp : p.1 ≤ b) :
    radialBoundaryCutoffTest b ε φ p = 0 := by
  have hx : (p.1 - b) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) hε.le
  simp only [radialBoundaryCutoffTest, Real.smoothTransition.zero_of_nonpos hx, zero_mul]

/-- The potentially singular cutoff-gradient term has a genuine uniform
bound, independent of every positive collar width ε. The derivative is
supported where 0≤t-b≤ε, and the odd test vanishes linearly there. -/
theorem radialOddTest_exists_uniform_cutoff_error_bound (b : ℝ) {φ : Plane → ℝ}
    (hφ : HasCompactSupport φ) (hSmooth : ContDiff ℝ ∞ φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ∀ t θ : ℝ,
      ‖(deriv Real.smoothTransition ((t - b) / ε) / ε) *
        radialOddTest b φ (t, θ)‖ ≤ M := by
  obtain ⟨C, hC, hTest⟩ := radialOddTest_exists_boundary_bound b hφ hSmooth
  obtain ⟨D, hD, hDeriv⟩ := smoothTransition_exists_deriv_bound
  refine ⟨D * C, mul_nonneg hD hC, ?_⟩
  intro ε hε t θ
  by_cases hlo : (t - b) / ε < 0
  · rw [transition_deriv_zero_lt hlo, zero_div, zero_mul, norm_zero]
    exact mul_nonneg hD hC
  by_cases hhi : 1 < (t - b) / ε
  · rw [transition_deriv_zero_gt hhi, zero_div, zero_mul, norm_zero]
    exact mul_nonneg hD hC
  have hlow : 0 ≤ t - b := by
    have h := (le_div_iff₀ hε).mp (le_of_not_gt hlo)
    simpa only [zero_mul] using h
  have hupp : t - b ≤ ε := (div_le_one hε).mp (le_of_not_gt hhi)
  have hTest' : ‖radialOddTest b φ (t, θ)‖ ≤ C * ε := by
    exact (hTest t θ).trans (mul_le_mul_of_nonneg_left
      (by simpa only [abs_of_nonneg hlow] using hupp) hC)
  calc
    ‖(deriv Real.smoothTransition ((t - b) / ε) / ε) *
        radialOddTest b φ (t, θ)‖ =
      (‖deriv Real.smoothTransition ((t - b) / ε)‖ / ε) *
        ‖radialOddTest b φ (t, θ)‖ := by
          rw [norm_mul, norm_div, Real.norm_of_nonneg hε.le]
    _ ≤ (D / ε) * (C * ε) :=
      mul_le_mul (div_le_div_of_nonneg_right (hDeriv _) hε.le) hTest'
        (norm_nonneg _) (div_nonneg hD hε.le)
    _ = D * C := by field_simp [hε.ne']

end ArithCoh.Archimedean.WentworthCollar
end
