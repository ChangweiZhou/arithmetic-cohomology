module

public import RequestProject.Jorgenson.ForwardFiniteLatticeGaussianCore
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Original general-period Poisson receiver declarations. Public names and
statements are preserved; extraction and proof-only normalization are recorded
separately. UNCOMPILED candidate until exact checking is recorded. -/

@[expose] public noncomputable section

open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The genuine direct lattice Gram quadratic dual to the original
closed complex-torus Laplacian's Fourier quadratic. -/
def originalSpinDualQuadratic (a b : ℝ) (k l : ℤ) : ℝ :=
  ((k : ℝ) + a * (l : ℝ)) ^ 2 + (b * (l : ℝ)) ^ 2

def originalSpinDualCoercivity (a b : ℝ) : ℝ :=
  b ^ 2 / (2 * b ^ 2 + 1 + 2 * a ^ 2)

theorem originalSpinDualCoercivity_pos (a b : ℝ)
    (hb : 0 < b) : 0 < originalSpinDualCoercivity a b := by
  unfold originalSpinDualCoercivity
  exact div_pos (sq_pos_of_pos hb) (by positivity)

/-- The actual dual Gram form obeys uniform positive definiteness,
with a concrete fully derived coefficient, not a free input bound. -/
theorem originalSpinDualQuadratic_coercive (a b : ℝ)
    (hb : 0 < b) (k l : ℤ) :
    originalSpinDualCoercivity a b *
      ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) ≤
        originalSpinDualQuadratic a b k l := by
  let D : ℝ := 2 * b ^ 2 + 1 + 2 * a ^ 2
  let Q : ℝ := originalSpinDualQuadratic a b k l
  have hD : 0 < D := by dsimp [D]; positivity
  have hid :
      D * Q - b ^ 2 * ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) =
        (1 + 2 * a ^ 2) * ((k : ℝ) + a * (l : ℝ)) ^ 2 +
          b ^ 2 * ((k : ℝ) + 2 * a * (l : ℝ)) ^ 2 +
          2 * (b ^ 2 * (l : ℝ)) ^ 2 := by
    dsimp [D,Q,originalSpinDualQuadratic]
    ring
  have hpositive :
      0 ≤ (1 + 2 * a ^ 2) * ((k : ℝ) + a * (l : ℝ)) ^ 2 +
          b ^ 2 * ((k : ℝ) + 2 * a * (l : ℝ)) ^ 2 +
          2 * (b ^ 2 * (l : ℝ)) ^ 2 := by positivity
  have hkey : b ^ 2 * ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) ≤ D * Q := by
    nlinarith [hid,hpositive]
  change (b ^ 2 / D) * _ ≤ Q
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀' hD).mpr hkey

/-- The exact dual positive Gaussian, with NO spin phase. -/
def originalSpinDualGaussian (a b t : ℝ) (p : Fin 2 → ℤ) : ℝ :=
  Real.exp (-originalSpinDualQuadratic a b (p 0) (p 1) / (4 * t))

/-- Quantitative comparison with the already checked-dimensional
shift-free lattice Gaussian. This ensures true absolute convergence
for every dual Gaussian series. -/
theorem originalSpinDualGaussian_le_isotropic
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t)
    (p : Fin 2 → ℤ) :
    originalSpinDualGaussian a b t p ≤
      finiteLatticeGaussian 2 (fun _ => 0)
        (originalSpinDualCoercivity a b / (4 * Real.pi * t)) p := by
  have hq := originalSpinDualQuadratic_coercive a b hb (p 0) (p 1)
  unfold originalSpinDualGaussian finiteLatticeGaussian
  apply Real.exp_le_exp.mpr
  have hpi : 0 < Real.pi := Real.pi_pos
  have heq :
      -Real.pi * (∑ i : Fin 2, ((p i : ℝ) + 0)^2) *
        (originalSpinDualCoercivity a b / (4 * Real.pi * t)) =
        -originalSpinDualCoercivity a b *
        ((p 0 : ℝ)^2+(p 1 : ℝ)^2) / (4 * t) := by
    simp only [Fin.sum_univ_two,add_zero]
    field_simp [hpi.ne',ht.ne'] <;> ring
  rw [heq]
  simpa only [neg_mul] using
    (div_le_div_of_nonneg_right (neg_le_neg hq)
      (show 0 ≤ 4 * t by positivity))

theorem originalSpinDualGaussian_summable
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    Summable (originalSpinDualGaussian a b t) := by
  have hc : 0 < originalSpinDualCoercivity a b :=
    originalSpinDualCoercivity_pos a b hb
  have hs : 0 < originalSpinDualCoercivity a b / (4 * Real.pi * t) :=
    div_pos hc (mul_pos (mul_pos (by norm_num) Real.pi_pos) ht)
  exact Summable.of_nonneg_of_le
    (fun p => (Real.exp_pos _).le)
    (fun p => originalSpinDualGaussian_le_isotropic a b t hb ht p)
    (finiteLatticeGaussian_summable 2 (fun _ => 0) _ hs)

end ArithCoh.Jorgenson.ForwardFlatTorus
