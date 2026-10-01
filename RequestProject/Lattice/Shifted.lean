module

public import RequestProject.Lattice.Gaussian

/-!
# Shifted theta sums

Summability, periodicity and the strict maximum principle `ϑ_Λ(x) < ϑ_Λ(0)` for `x ∉ Λ`.
-/

@[expose] public section

noncomputable section

open Module Submodule Real MeasureTheory

namespace ArithCoh

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma summable_gaussian_shift {t : ℝ} (ht : 0 < t) (x : V) :
    Summable fun g : Λ => Real.exp (-π * t * ‖x + g‖ ^ 2) := by
  refine ((summable_gaussian Λ (half_pos ht)).mul_left (Real.exp (π * t * ‖x‖ ^ 2))).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le) (fun g => ?_)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : ‖(g : V)‖ ≤ ‖x + g‖ + ‖x‖ := by
    calc ‖(g : V)‖ = ‖(x + g) - x‖ := by simp
      _ ≤ ‖x + g‖ + ‖x‖ := norm_sub_le _ _
  have h2 : ‖(g : V)‖ ^ 2 ≤ 2 * ‖x + g‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x + g‖ - ‖x‖), mul_self_le_mul_self (norm_nonneg _) h1]
  have hpt : 0 < π * t := by positivity
  nlinarith

lemma shifted_theta_add_mem {t : ℝ} (x : V) {l : V} (hl : l ∈ Λ) :
    ∑' g : Λ, Real.exp (-π * t * ‖(x + l) + g‖ ^ 2) =
      ∑' g : Λ, Real.exp (-π * t * ‖x + g‖ ^ 2) := by
  conv_rhs => rw [← (Equiv.addLeft (⟨l, hl⟩ : Λ)).tsum_eq]
  refine tsum_congr fun g => ?_
  simp [add_assoc]

variable [MeasurableSpace V] [BorelSpace V]

/-- The strict maximum principle: `ϑ_Λ(x) < ϑ_Λ(0)` for `x ∉ Λ`. -/
theorem shifted_theta_lt {t : ℝ} (ht : 0 < t) {x : V} (hx : x ∉ Λ) :
    ∑' g : Λ, Real.exp (-π * t * ‖x + g‖ ^ 2) < theta Λ t := by
  rw [poisson_gaussian_shift Λ ht x, theta_poisson Λ ht, theta, mul_comm (t ^ _)]
  have hs := summable_gaussian (dualLattice Λ) (inv_pos.mpr ht)
  have hsc : Summable fun w : dualLattice Λ =>
      Real.exp (-π * t⁻¹ * ‖(w : V)‖ ^ 2) * Real.cos (2 * π * inner ℝ (w : V) x) := by
    refine hs.of_norm_bounded (fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hx' : x ∉ dualLattice (dualLattice Λ) := by rwa [dualLattice_dualLattice]
  rw [mem_dualLattice] at hx'
  push_neg at hx'
  obtain ⟨w, hw, hwn⟩ := hx'
  have hcos : Real.cos (2 * π * inner ℝ w x) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) (fun h => ?_)
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h
    have h2 : (2 * π) * (inner ℝ w x - n) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Real.pi_pos.ne' (by linarith)
    · exact hwn n (by linarith)
  have hlt : ∑' w : dualLattice Λ,
      Real.exp (-π * t⁻¹ * ‖(w : V)‖ ^ 2) * Real.cos (2 * π * inner ℝ (w : V) x) <
      ∑' w : dualLattice Λ, Real.exp (-π * t⁻¹ * ‖(w : V)‖ ^ 2) :=
    Summable.tsum_lt_tsum (i := (⟨w, hw⟩ : dualLattice Λ))
      (fun w => mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _))
      (mul_lt_of_lt_one_right (Real.exp_pos _) hcos) hsc hs
  exact mul_lt_mul_of_pos_left hlt
    (mul_pos (inv_pos.mpr (covolume_pos' Λ)) (by positivity))

end ArithCoh
