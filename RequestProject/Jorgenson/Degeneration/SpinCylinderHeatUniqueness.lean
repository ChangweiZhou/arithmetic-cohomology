module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatEquation
public import RequestProject.Jorgenson.Degeneration.SpinCylinderEnergy
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Uniqueness for the original cylinder heat equation -/
@[expose] public noncomputable section
open Set Topology Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- A classical L² heat trajectory for the actual cylinder Laplacian with zero initial
value vanishes. No uniqueness or semigroup identification is an assumption. -/
theorem cylinderHeat_zero_solution (ℓ : ℝ) (hℓ : ℓ ≠ 0) (v : ℝ → CylinderL2)
    (hdom : ∀ t : ℝ, 0 < t → v t ∈ (closedCylinderLaplacian ℓ hℓ).domain)
    (hpde : ∀ (t : ℝ) (ht : 0 < t),
      HasDerivAt v (-(closedCylinderLaplacian ℓ hℓ ⟨v t, hdom t ht⟩)) t)
    (hinit : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ t : ℝ, 0 < t → v t = 0 := by
  have hr (x y : CylinderL2) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
    simpa only [RCLike.re_eq_complex_re] using
      (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (𝕜 := ℂ) x y).symm
  let g : ℝ → ℝ := fun t => ‖v t‖ ^ 2
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt g (-2 * (⟪closedCylinderLaplacian ℓ hℓ ⟨v t, hdom t ht⟩, v t⟫_ℂ).re) t := by
    have hh := (hpde t ht).norm_sq
    convert hh using 1
    rw [hr, inner_neg_right, Complex.neg_re, ← RCLike.re_eq_complex_re,
      inner_re_symm (𝕜 := ℂ)]
    ring
  have ha : AntitoneOn g (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htp : 0 < t := interior_subset ht
      rw [(hd t htp).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (closedCylinderLaplacian_nonnegative ℓ hℓ ⟨v t, hdom t htp⟩)
  have hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hinit.norm.pow 2
  intro t ht
  have hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), g t ≤ g s := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds ht : ∀ᶠ s in 𝓝 (0 : ℝ), s < t).filter_mono nhdsWithin_le_nhds]
      with s hs hst
    exact ha hs ht hst.le
  have hz : g t ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hg hb
  have he : ‖v t‖ = 0 := by dsimp [g] at hz; nlinarith [norm_nonneg (v t)]
  exact norm_eq_zero.mp he

/-- The constructed heat operator is the unique classical positive-time L² solution
of the original cylinder equation with the specified strong initial value. -/
theorem cylinderHeat_solution_unique (ℓ : ℝ) (hℓ : ℓ ≠ 0) (u : CylinderL2)
    (v : ℝ → CylinderL2)
    (hdom : ∀ t : ℝ, 0 < t → v t ∈ (closedCylinderLaplacian ℓ hℓ).domain)
    (hpde : ∀ (t : ℝ) (ht : 0 < t),
      HasDerivAt v (-(closedCylinderLaplacian ℓ hℓ ⟨v t, hdom t ht⟩)) t)
    (hinit : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 u)) :
    ∀ t : ℝ, 0 < t → v t = cylinderHeatPositiveTime ℓ hℓ t u := by
  let z : ℝ → CylinderL2 := fun t => v t - cylinderHeatPositiveTime ℓ hℓ t u
  have hzdom (t : ℝ) (ht : 0 < t) : z t ∈ (closedCylinderLaplacian ℓ hℓ).domain :=
    (closedCylinderLaplacian ℓ hℓ).domain.sub_mem (hdom t ht)
      (cylinderHeat_mem_laplacianDomain ℓ hℓ ht u)
  have hzpde (t : ℝ) (ht : 0 < t) :
      HasDerivAt z (-(closedCylinderLaplacian ℓ hℓ ⟨z t, hzdom t ht⟩)) t := by
    have he : closedCylinderLaplacian ℓ hℓ ⟨z t, hzdom t ht⟩ =
        closedCylinderLaplacian ℓ hℓ ⟨v t, hdom t ht⟩ -
        closedCylinderLaplacian ℓ hℓ
          ⟨cylinderHeatPositiveTime ℓ hℓ t u, cylinderHeat_mem_laplacianDomain ℓ hℓ ht u⟩ :=
      by
        change closedCylinderLaplacian ℓ hℓ
          ((⟨v t, hdom t ht⟩ : (closedCylinderLaplacian ℓ hℓ).domain) -
            ⟨cylinderHeatPositiveTime ℓ hℓ t u, cylinderHeat_mem_laplacianDomain ℓ hℓ ht u⟩) = _
        exact (closedCylinderLaplacian ℓ hℓ).map_sub _ _
    rw [he]
    convert (hpde t ht).sub (cylinderHeat_original_heatEquation ℓ hℓ ht u) using 1 <;> abel
  have hzinit : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [sub_self] using hinit.sub (cylinderHeat_tendsto_initial ℓ hℓ u)
  intro t ht
  exact sub_eq_zero.mp (cylinderHeat_zero_solution ℓ hℓ z hzdom hzpde hzinit t ht)

end ArithCoh.Jorgenson.Degeneration.Spin
