module

public import RequestProject.Jorgenson.ForwardFlatTorusFourierModes
public import RequestProject.Jorgenson.ForwardFiniteLatticeGaussian
public import Mathlib.Tactic.FieldSimp

/-!
# Explicit elliptic coercivity and convergence of the actual Fourier heat series

UNCOMPILED CANDIDATE. The coefficient bound is derived from the literal
square-completed eigenvalue, with an explicit positive numerical constant.
Identification of this series with a geometric heat trace is separate.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

def flatTorusCoercivity (a b : ℝ) : ℝ :=
  4 * Real.pi ^ 2 / (2 * b ^ 2 + 1 + 2 * a ^ 2)

theorem flatTorusCoercivity_pos (a b : ℝ) : 0 < flatTorusCoercivity a b := by
  unfold flatTorusCoercivity
  positivity

/-- A literal sum-of-squares calculation controls both real frequencies. -/
theorem flatTorusEigenvalue_coercive (a b u v : ℝ) (hb : b ≠ 0) :
    flatTorusCoercivity a b * (u ^ 2 + v ^ 2) ≤ flatTorusEigenvalue a b u v := by
  have hD : 0 < 2 * b ^ 2 + 1 + 2 * a ^ 2 := by positivity
  have hQ : b ^ 2 * (u ^ 2 + v ^ 2) ≤
      (2 * b ^ 2 + 1 + 2 * a ^ 2) * ((v - a * u) ^ 2 + (b * u) ^ 2) := by
    rw [← sub_nonneg]
    have heq :
        (2 * b ^ 2 + 1 + 2 * a ^ 2) * ((v - a * u) ^ 2 + (b * u) ^ 2) -
          b ^ 2 * (u ^ 2 + v ^ 2) =
        (1 + 2 * a ^ 2) * (v - a * u) ^ 2 +
          b ^ 2 * (v - 2 * a * u) ^ 2 + 2 * (b ^ 2 * u) ^ 2 := by ring
    rw [heq]
    positivity
  unfold flatTorusCoercivity flatTorusEigenvalue
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_le_div_iff₀ hD (sq_pos_of_ne_zero hb)).mpr
  calc
    _ = (4 * Real.pi ^ 2) * (b ^ 2 * (u ^ 2 + v ^ 2)) := by ring
    _ ≤ (4 * Real.pi ^ 2) *
        ((2 * b ^ 2 + 1 + 2 * a ^ 2) * ((v - a * u) ^ 2 + (b * u) ^ 2)) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = _ := by ring

theorem flatTorusEigenvalue_nonneg (a b u v : ℝ) :
    0 ≤ flatTorusEigenvalue a b u v := by
  unfold flatTorusEigenvalue
  positivity

theorem flatTorusEigenvalue_eq_zero_iff (a b u v : ℝ) (hb : b ≠ 0) :
    flatTorusEigenvalue a b u v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have hu : u = 0 := by
      by_contra hu
      exact (ne_of_gt (flatTorusEigenvalue_pos a b u v hb (Or.inl hu))) h
    have hv : v = 0 := by
      by_contra hv
      exact (ne_of_gt (flatTorusEigenvalue_pos a b u v hb (Or.inr hv))) h
    exact ⟨hu, hv⟩
  · rintro ⟨rfl, rfl⟩
    simp [flatTorusEigenvalue]

/-- Absolute convergence of the actual integer-frequency heat exponential
series, including its constant mode, at every positive time. -/
theorem flatTorusFourierHeat_summable (a b t : ℝ) (hb : b ≠ 0) (ht : 0 < t) :
    Summable (fun k : Fin 2 → ℤ =>
      Real.exp (-t * flatTorusEigenvalue a b (k 0) (k 1))) := by
  let c := flatTorusCoercivity a b
  have hc : 0 < c := flatTorusCoercivity_pos a b
  have hs := finiteLatticeGaussian_summable 2 (fun _ => 0) (t * c / Real.pi)
    (div_pos (mul_pos ht hc) Real.pi_pos)
  apply Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_) hs
  unfold finiteLatticeGaussian
  apply Real.exp_le_exp.mpr
  have hq : c * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) ≤
      flatTorusEigenvalue a b (k 0) (k 1) :=
    flatTorusEigenvalue_coercive a b (k 0) (k 1) hb
  have heq : -Real.pi * (∑ i : Fin 2, ((k i : ℝ) + 0) ^ 2) *
      (t * c / Real.pi) = -t * (c * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) := by
    simp only [Fin.sum_univ_two, add_zero]
    field_simp [Real.pi_ne_zero]
  rw [heq]
  exact mul_le_mul_of_nonpos_left hq (neg_nonpos.mpr ht.le)

end ArithCoh.Jorgenson.ForwardFlatTorus
