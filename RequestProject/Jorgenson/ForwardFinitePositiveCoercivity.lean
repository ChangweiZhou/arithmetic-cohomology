module

public import RequestProject.Jorgenson.ForwardFinitePeriodCoercivity
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact

/-!
# Fixed finite-dimensional coercivity from strict positivity

UNCOMPILED CANDIDATE, outside the admitted source closure.
Compactness of the actual finite-dimensional unit sphere derives a numeric
coercivity constant from strict positivity of the quadratic form.
-/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Strict positivity of a finite quadratic form supplies a coercivity
constant. The empty-index case is handled by the same compactness argument. -/
theorem finitePositiveQuadratic_exists_coercivity (g : ℕ)
    (A : Fin g → Fin g → ℝ)
    (hpos : ∀ v : Fin g → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, A i j * v i * v j) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin g → ℝ,
      c * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, A i j * v i * v j := by
  classical
  let q : (Fin g → ℝ) → ℝ := fun v => ∑ i, ∑ j, A i j * v i * v j
  have hq : Continuous q := by
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro j _
    exact (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)
  have hs := isCompact_sphere (0 : Fin g → ℝ) 1
  obtain ⟨c, hc, hmin⟩ := hs.exists_forall_le' hq.continuousOn
    (a := (0 : ℝ)) (fun v hv => hpos v (by
      intro hz
      simpa [hz] using hv))
  have hscale (a : ℝ) (v : Fin g → ℝ) : q (a • v) = a ^ 2 * q v := by
    dsimp [q]
    have ht (i j : Fin g) : A i j * (a * v i) * (a * v j) =
        a ^ 2 * (A i j * v i * v j) := by ring
    simp_rw [ht, ← Finset.mul_sum]
  have hnorm (v : Fin g → ℝ) : c * ‖v‖ ^ 2 ≤ q v := by
    by_cases hv : v = 0
    · subst v
      simp [q]
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let w : Fin g → ℝ := ‖v‖⁻¹ • v
    have hwn : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ hvn]
    have hw : w ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hwn
    have hvw : ‖v‖ • w = v := by
      dsimp [w]
      rw [smul_smul, mul_inv_cancel₀ hvn, one_smul]
    calc
      _ ≤ q w * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hmin w hw) (sq_nonneg _)
      _ = q (‖v‖ • w) :=
        (mul_comm (q w) (‖v‖ ^ 2)).trans (hscale ‖v‖ w).symm
      _ = q v := by rw [hvw]
  have hg : 0 < (g : ℝ) + 1 := by positivity
  refine ⟨c / ((g : ℝ) + 1), div_pos hc hg, ?_⟩
  intro v
  have hsum : (∑ i, (v i) ^ 2) ≤ (g : ℝ) * ‖v‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin g, ‖v‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hvi : |v i| ≤ ‖v‖ := norm_le_pi_norm v i
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (v i)) (norm_nonneg v)).mpr hvi
      _ = _ := by simp
  have hcg : (c / ((g : ℝ) + 1)) * (g : ℝ) ≤ c := by
    have heq : c / ((g : ℝ) + 1) * ((g : ℝ) + 1) = c := div_mul_cancel₀ _ (ne_of_gt hg)
    have hp : 0 < c / ((g : ℝ) + 1) := div_pos hc hg
    nlinarith
  calc
    _ ≤ (c / ((g : ℝ) + 1)) * ((g : ℝ) * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (div_pos hc hg).le
    _ ≤ c * ‖v‖ ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcg (sq_nonneg _)
    _ ≤ _ := hnorm v

end ArithCoh.Jorgenson.ForwardThetaGaussian
