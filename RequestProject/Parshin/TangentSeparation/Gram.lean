module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.TangentSeparation

/-- Determinant polynomial of the arrowhead Gram matrix, with conjugate entries
represented separately. Substitute d_i = conjugate(c_i) in the Hermitian case. -/
theorem arrowhead_determinant {K : Type*} [CommRing K] (c1 c2 d1 d2 x : K) :
    Matrix.det !![2-x, -c1, -c2; -d1, 1-x, 0; -d2, 0, 1-x] =
      (1-x)*((2-x)*(1-x)-(c1*d1+c2*d2)) := by
  rw [Matrix.det_fin_three]
  simp
  ring

theorem spectral_roots (s : ℝ) (hs : 0 ≤ s) :
    let lo := (3-Real.sqrt (1+4*s))/2
    let hi := (3+Real.sqrt (1+4*s))/2
    (2-lo)*(1-lo)-s = 0 ∧ (2-hi)*(1-hi)-s = 0 := by
  have hh := Real.sq_sqrt (show 0 ≤ 1+4*s by linarith)
  dsimp
  constructor <;> nlinarith

theorem good_region_root_bounds (s : ℝ) (hs1 : s ≤ 1) :
    0 < (3-Real.sqrt 5)/2 ∧
    (3-Real.sqrt 5)/2 ≤ (3-Real.sqrt (1+4*s))/2 ∧
    (3+Real.sqrt (1+4*s))/2 ≤ (3+Real.sqrt 5)/2 := by
  have hroot := Real.sqrt_le_sqrt (show 1+4*s ≤ 5 by linarith)
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg (5 : ℝ)
  constructor
  · nlinarith
  · constructor <;> linarith

theorem coincident_tangent_roots :
    (3-Real.sqrt (1+4*(2:ℝ)))/2 = 0 ∧
    (3+Real.sqrt (1+4*(2:ℝ)))/2 = 3 := by norm_num

end ArithCoh.Parshin.TangentSeparation
