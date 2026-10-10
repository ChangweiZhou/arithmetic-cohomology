module

public import RequestProject.Archimedean.L2DiagonalOperator
public import Mathlib.Analysis.Normed.Group.Tannery

/-! New reconstruction, 2026-10-09; requires fresh Lean validation.
Uniformly bounded coordinate multipliers act strongly continuously whenever
each actual scalar coefficient is continuous. Dominated convergence uses the
input's summable square coefficients, for any Hilbert basis index type. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace ArithCoh.Archimedean

theorem continuous_l2DiagonalOperator_apply
    {α ι : Type*} [TopologicalSpace α] (m : α → ι → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hm : ∀ t i, ‖m t i‖ ≤ M)
    (hc : ∀ i, Continuous (fun t => m t i)) (f : ℓ²(ι, ℂ)) :
    Continuous (fun t => l2DiagonalOperator (m t) hM (hm t) f) := by
  let q := fun t => l2DiagonalOperator (m t) hM (hm t) f
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := (l2_norm_sq_summable f).mul_left ((2 * M) ^ 2)
  have hp (i : ι) : Tendsto
      (fun t => ‖m t i * f i - m t₀ i * f i‖ ^ 2) (𝓝 t₀) (𝓝 (0 : ℝ)) := by
    have hcont : Continuous (fun t => ‖m t i * f i - m t₀ i * f i‖ ^ 2) :=
      (((hc i).mul continuous_const).sub continuous_const).norm.pow 2
    simpa using hcont.tendsto t₀
  have hb (t : α) (i : ι) :
      ‖‖m t i * f i - m t₀ i * f i‖ ^ 2‖ ≤ (2 * M) ^ 2 * ‖f i‖ ^ 2 := by
    have hn : ‖m t i * f i - m t₀ i * f i‖ ≤ (2 * M) * ‖f i‖ := by
      calc
        _ ≤ ‖m t i * f i‖ + ‖m t₀ i * f i‖ := norm_sub_le _ _
        _ ≤ M * ‖f i‖ + M * ‖f i‖ := by
          simp only [norm_mul]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (hm t i) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hm t₀ i) (norm_nonneg _))
        _ = _ := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg
      (‖m t i * f i - m t₀ i * f i‖))]
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) hn 2
  have ht := tendsto_tsum_of_dominated_convergence hs hp
    (Eventually.of_forall (fun t => hb t))
  have hsq : Tendsto (fun t => ‖q t - q t₀‖ ^ 2) (𝓝 t₀) (𝓝 (0 : ℝ)) := by
    simpa only [l2_norm_sq_eq_tsum, q, lp.coeFn_sub, Pi.sub_apply,
      l2DiagonalOperator_apply, tsum_zero] using ht
  have hn := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Real.sqrt_zero] at hn
  exact hn.congr' (Eventually.of_forall (fun t => Real.sqrt_sq (norm_nonneg (q t - q t₀))))

end ArithCoh.Archimedean
