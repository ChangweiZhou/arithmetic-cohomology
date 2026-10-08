module

public import RequestProject.DRR.HorizontalIteration.Geometry
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Horizontal determinant Riemann--Roch without assuming quadraticity

For an actual line bundle `N` and a horizontal effective relative Cartier
divisor `D`, write `r = Norm_D(N)`, `s = Norm_D(O(D))`,
`b = Det H⁰(D, O_D)`, and `l = λ(N)`. Actual repeated twists satisfy

* `λ(N(nD)) = l r^n s^(n(n+1)/2) b^n`,
* `λ(N(-nD)) = l (r⁻¹)^n s^(n(n-1)/2) (b⁻¹)^n`.

These are equalities in `Pic O_K`, including integral cohomology torsion.
They are derived from the proved insertion sequence and norm multiplicativity,
not from an assumed CUBE or DRR statement. They do not assert a canonical
determinant-line isomorphism or a metric isometry.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.RelativeCanonical ArithCoh.Curves
open ArithCoh.DRR.Divisor
open scoped BigOperators

namespace ArithCoh.DRR.HorizontalIteration

/-- The normal-factor exponent for positive twists. -/
def triangleUp (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (i + 1)

/-- The normal-factor exponent for negative twists. -/
def triangleDown (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, i

@[simp] theorem triangleUp_zero : triangleUp 0 = 0 := rfl
@[simp] theorem triangleDown_zero : triangleDown 0 = 0 := rfl

theorem triangleUp_succ (n : ℕ) : triangleUp (n+1) = triangleUp n + (n+1) :=
  Finset.sum_range_succ _ _

theorem triangleDown_succ (n : ℕ) : triangleDown (n+1) = triangleDown n + n :=
  Finset.sum_range_succ _ _

theorem triangleDown_closed (n : ℕ) : triangleDown n = n * (n-1) / 2 :=
  Finset.sum_range_id n

theorem triangleUp_eq_triangleDown_succ (n : ℕ) : triangleUp n = triangleDown (n+1) := by
  simp [triangleUp, triangleDown, Finset.sum_range_succ']

theorem triangleUp_closed (n : ℕ) : triangleUp n = n * (n+1) / 2 := by
  rw [triangleUp_eq_triangleDown_succ, triangleDown_closed, Nat.add_sub_cancel]
  rw [Nat.mul_comm]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- Repeated positive twists, each constructed as an actual locally rank-one sheaf. -/
def CurveLine.upIter (N : CurveLine C) : ℕ → CurveLine C
  | 0 => N
  | n+1 => (upIter N n).up C E

/-- Repeated kernels of restriction to `D`, each an actual line bundle. -/
def CurveLine.downIter (N : CurveLine C) : ℕ → CurveLine C
  | 0 => N
  | n+1 => (downIter N n).down C E

theorem norm_upIter (N : CurveLine C) (n : ℕ) :
    (N.upIter C E n).norm C E = N.norm C E * selfNorm C E ^ n := by
  induction n with
  | zero => simp [CurveLine.upIter]
  | succ n ih =>
    rw [CurveLine.upIter, norm_up, ih, pow_succ, mul_assoc]

theorem norm_downIter (N : CurveLine C) (n : ℕ) :
    (N.downIter C E n).norm C E = N.norm C E * ((selfNorm C E)⁻¹) ^ n := by
  induction n with
  | zero => simp [CurveLine.downIter]
  | succ n ih =>
    rw [CurveLine.downIter, norm_down, ih, pow_succ, mul_assoc]

/-- Horizontal determinant formula for all nonnegative positive twists. -/
theorem lambda_upIter (N : CurveLine C) (n : ℕ) :
    (N.upIter C E n).lambda C = N.lambda C * N.norm C E ^ n *
      selfNorm C E ^ triangleUp n * baseDet C E ^ n := by
  induction n with
  | zero => simp [CurveLine.upIter]
  | succ n ih =>
    rw [CurveLine.upIter, lambda_up, ih, norm_upIter, triangleUp_succ]
    simp only [pow_add, pow_succ]
    apply Additive.ofMul.injective
    simp only [ofMul_mul]
    abel

/-- Horizontal determinant formula for all nonnegative negative twists. -/
theorem lambda_downIter (N : CurveLine C) (n : ℕ) :
    (N.downIter C E n).lambda C = N.lambda C * ((N.norm C E)⁻¹) ^ n *
      selfNorm C E ^ triangleDown n * ((baseDet C E)⁻¹) ^ n := by
  induction n with
  | zero => simp [CurveLine.downIter]
  | succ n ih =>
    rw [CurveLine.downIter, lambda_down, ih, norm_downIter, mul_inv,
      ← inv_pow, inv_inv, triangleDown_succ]
    simp only [pow_add, pow_succ]
    apply Additive.ofMul.injective
    simp only [ofMul_mul]
    abel

theorem lambda_upIter_closed (N : CurveLine C) (n : ℕ) :
    (N.upIter C E n).lambda C = N.lambda C * N.norm C E ^ n *
      selfNorm C E ^ (n * (n+1) / 2) * baseDet C E ^ n := by
  rw [lambda_upIter, triangleUp_closed]

theorem lambda_downIter_closed (N : CurveLine C) (n : ℕ) :
    (N.downIter C E n).lambda C = N.lambda C * ((N.norm C E)⁻¹) ^ n *
      selfNorm C E ^ (n * (n-1) / 2) * ((baseDet C E)⁻¹) ^ n := by
  rw [lambda_downIter, triangleDown_closed]

/-- The second difference of positive twists is the actual normal norm line. -/
theorem lambda_up_secondDifference (N : CurveLine C) :
    (N.up C E |>.up C E).lambda C * N.lambda C =
      (N.up C E).lambda C ^ 2 * selfNorm C E := by
  rw [lambda_up, norm_up, lambda_up, pow_two]
  apply Additive.ofMul.injective
  simp only [ofMul_mul]
  abel

/-- The same second difference holds for negative twists. -/
theorem lambda_down_secondDifference (N : CurveLine C) :
    (N.down C E |>.down C E).lambda C * N.lambda C =
      (N.down C E).lambda C ^ 2 * selfNorm C E := by
  rw [lambda_down, norm_down, lambda_down, mul_inv, inv_inv, pow_two]
  apply Additive.ofMul.injective
  simp only [ofMul_mul]
  abel

end ArithCoh.DRR.HorizontalIteration
