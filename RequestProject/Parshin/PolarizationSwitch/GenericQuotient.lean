import Mathlib.Tactic

/-! The source pencil itself has an explicit fixed elliptic quotient.
This is not the new polarized degree-64 quotient or a full generic Ciani split.
-/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PolarizationSwitch

variable {K : Type*} [Field K] [CharZero K]

def sourceBinary (x : K) : K := (x^2+2)*(x^2-8*x-2)
def sourceAffine (u v x y : K) : K := (v*x-y^2)^2-u^2*sourceBinary x

theorem source_sign_involution (u v x y : K) :
    sourceAffine u v x (-y) = sourceAffine u v x y := by
  unfold sourceAffine
  ring

/-- Literal map on u ≠ 0 in the Z=1 chart to the fixed genus-one equation.
The polynomial separability and geometric genus-one identification are separate.
-/
theorem generic_elliptic_quotient (u v x y : K) (hu : u ≠ 0)
    (hCurve : sourceAffine u v x y = 0) :
    ((v*x-y^2)/u)^2 = sourceBinary x := by
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hu)]
  unfold sourceAffine at hCurve
  linear_combination hCurve

def sourceBinaryDerivative (x : K) : K := 4*x^3-24*x^2-16

theorem fixed_quotient_bezout (x : K) :
    (-8*x^2+52*x-20)*sourceBinary x+
      (2*x^3-17*x^2+7*x-22)*sourceBinaryDerivative x = 432 := by
  unfold sourceBinary sourceBinaryDerivative
  ring

theorem fixed_quotient_separable (x : K) :
    ¬(sourceBinary x = 0 ∧ sourceBinaryDerivative x = 0) := by
  rintro ⟨h, hd⟩
  have hh := fixed_quotient_bezout x
  rw [h, hd] at hh
  norm_num at hh

def binaryQuarticJ (a b c d e : ℚ) : ℚ :=
  let I := 12*a*e-3*b*d+c^2
  let J := 72*a*c*e+9*b*c*d-27*a*d^2-27*b^2*e-2*c^3
  6912*I^3/(4*I^3-J^2)

theorem fixed_quotient_j : binaryQuarticJ 1 (-8) 0 (-16) (-4) = 1728 := by
  norm_num [binaryQuarticJ]

end ArithCoh.Parshin.PolarizationSwitch
