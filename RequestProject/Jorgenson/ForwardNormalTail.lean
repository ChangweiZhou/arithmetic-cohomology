module

public import RequestProject.Jorgenson.ForwardOuterSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Forward Jorgenson: quantitative normal Gaussian tail

The square-growth inequality is the source of a *Gaussian* N^2 tail,
not merely the older geometric exp(-c*N) estimate.  This file works
with actual natural-indexed infinite sums; no spectral or degeneration
hypotheses are introduced.

Lean elaboration was unavailable in the authoring runtime. These proof
terms must be kernel-checked before integration into the Jorgenson graph.
-/

@[expose] public noncomputable section

open scoped Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- The gap between consecutive squares grows with N. -/
theorem normalSquareGrowth (N j : ℕ) :
    (((N + 1 : ℕ) : ℝ) ^ 2 + ((2 * N + 3 : ℕ) : ℝ) * (j : ℝ)) ≤
      (((N + 1 + j : ℕ) : ℝ) ^ 2) := by
  have hj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
    cases j with
    | zero => norm_num
    | succ k =>
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))
      nlinarith
  push_cast
  nlinarith

/-- Exact Gaussian domination by a geometric progression whose ratio
improves with the cut-off N. -/
theorem normalGaussian_square_geometric
    (κ : ℝ) (hκ : 0 < κ) (N j : ℕ) :
    normalGaussian κ ((N + 1 + j : ℕ) : ℤ) ≤
      Real.exp (-Real.pi * κ * (((N + 1 : ℕ) : ℝ) ^ 2)) *
        (Real.exp (-Real.pi * κ * ((2 * N + 3 : ℕ) : ℝ))) ^ j := by
  have hneg : -Real.pi * κ ≤ 0 := by
    nlinarith [mul_pos Real.pi_pos hκ]
  have hmul := mul_le_mul_of_nonpos_left (normalSquareGrowth N j) hneg
  have hnat :
      Real.exp ((-Real.pi * κ) * (((2 * N + 3 : ℕ) : ℝ) * (j : ℝ))) =
        (Real.exp ((-Real.pi * κ) * ((2 * N + 3 : ℕ) : ℝ))) ^ j := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    normalGaussian κ ((N + 1 + j : ℕ) : ℤ) =
        Real.exp ((-Real.pi * κ) * (((N + 1 + j : ℕ) : ℝ) ^ 2)) := by
      simp only [normalGaussian, Int.cast_natCast]
      ring
    _ ≤ Real.exp ((-Real.pi * κ) *
          ((((N + 1 : ℕ) : ℝ) ^ 2) +
            ((2 * N + 3 : ℕ) : ℝ) * (j : ℝ))) :=
        Real.exp_le_exp.mpr hmul
    _ = Real.exp (-Real.pi * κ * (((N + 1 : ℕ) : ℝ) ^ 2)) *
          (Real.exp (-Real.pi * κ * ((2 * N + 3 : ℕ) : ℝ))) ^ j := by
      rw [mul_add, Real.exp_add, hnat]
      ring

/-- Concrete (one-sided) positive normal-index tail. -/
def positiveNormalGaussianTail (κ : ℝ) (N : ℕ) : ℝ :=
  ∑' j : ℕ, normalGaussian κ ((N + 1 + j : ℕ) : ℤ)

/-- The sharp geometric envelope has a Gaussian leading factor
exp(-πκ(N+1)^2) and ratio exp(-πκ(2N+3)). -/
theorem positiveNormalGaussianTail_le
    (κ : ℝ) (hκ : 0 < κ) (N : ℕ) :
    positiveNormalGaussianTail κ N ≤
      Real.exp (-Real.pi * κ * (((N + 1 : ℕ) : ℝ) ^ 2)) /
      (1 - Real.exp (-Real.pi * κ * ((2 * N + 3 : ℕ) : ℝ))) := by
  let E : ℝ := Real.exp (-Real.pi * κ * (((N + 1 : ℕ) : ℝ) ^ 2))
  let q : ℝ := Real.exp (-Real.pi * κ * ((2 * N + 3 : ℕ) : ℝ))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    have hN : (0 : ℝ) < ((2 * N + 3 : ℕ) : ℝ) := by positivity
    nlinarith [mul_pos (mul_pos Real.pi_pos hκ) hN]
  have hgeom : Summable (fun j : ℕ => E * q ^ j) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left E
  have hterm (j : ℕ) :
      normalGaussian κ ((N + 1 + j : ℕ) : ℤ) ≤ E * q ^ j :=
    normalGaussian_square_geometric κ hκ N j
  have hs : Summable (fun j : ℕ =>
      normalGaussian κ ((N + 1 + j : ℕ) : ℤ)) :=
    .of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hterm hgeom
  calc
    positiveNormalGaussianTail κ N ≤ (∑' j : ℕ, E * q ^ j) := by
      exact hs.tsum_mono hgeom hterm
    _ = E / (1 - q) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
      simp only [div_eq_mul_inv]

/-- The normal Gaussian is even, so its negative-index tail has the
same bound, with no symmetry assumption on the complex theta phase. -/
theorem normalGaussian_neg (κ : ℝ) (n : ℤ) :
    normalGaussian κ (-n) = normalGaussian κ n := by
  simp [normalGaussian]

end ArithCoh.Jorgenson.ForwardThetaGaussian
