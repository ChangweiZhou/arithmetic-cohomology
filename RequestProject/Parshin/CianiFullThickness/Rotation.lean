module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiFullThickness
section
variable {K : Type*} [Field K]
def equation (q a X Y Z : K) : K := (X*Z-Y^2)^2-q*(X^4+a*X^2*Z^2+Z^4)

/-- Literal rotation of the plane equation; no quotient scheme is postulated. -/
theorem equation_rotation (q a X Y Z ζ : K) (hζ : ζ^4 = -1) :
    equation q a (ζ*X) Y (Z/ζ) = equation (-q) (-a) X Y Z := by
  have hz : ζ ≠ 0 := by intro h; simp [h] at hζ
  have hxz : (ζ*X)*(Z/ζ) = X*Z := by field_simp
  have hcross : (ζ*X)^2*(Z/ζ)^2 = X^2*Z^2 := by field_simp
  unfold equation
  rw [hxz, show a*(ζ*X)^2*(Z/ζ)^2 = a*(X^2*Z^2) by rw [mul_assoc, hcross],
    mul_pow, div_pow, hζ]
  ring

theorem alternate_involution_preserves (q a X Y Z i : K) (hi : i^2 = -1) :
    equation q a (i*Z) Y (-i*X) = equation q a X Y Z := by
  have hi4 : i^4 = 1 := by
    calc
      _ = (i^2)^2 := by ring
      _ = 1 := by rw [hi]; ring
  unfold equation
  linear_combination (X^2*Z^2-q*(Z^4+a*X^2*Z^2+X^4))*hi4 + 2*X*Z*Y^2*hi

theorem alternate_involution_square (X Y Z i : K) (hi : i^2 = -1) :
    (i*(-i*X), Y, -i*(i*Z)) = (X,Y,Z) := by
  have hx : i*(-i*X) = X := by linear_combination -X*hi
  have hz : -i*(i*Z) = Z := by linear_combination -Z*hi
  rw [hx,hz]
end

noncomputable section
def originalJ (x : ℝ) : ℝ := 64*(1+3*x)^3/(x*(1-x)^2)
def switchedJ (x : ℝ) : ℝ := 64*(4-3*x)^3/((1-x)*x^2)
def chooseParameter (x : ℝ) : ℝ := if 1/2 ≤ x then x else 1-x

theorem parameter_complement (a q : ℝ) :
    1-(a+2)*(1+(2-a)*q)/4 = (2-a)*(1-(a+2)*q)/4 := by ring

theorem switch_identity (x : ℝ) : originalJ x = switchedJ (1-x) := by
  unfold originalJ switchedJ
  congr 1 <;> ring

theorem choice_properties (x : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    1/2 ≤ chooseParameter x ∧ chooseParameter x ≠ 1 ∧
    (if 1/2 ≤ x then switchedJ x else originalJ x) = switchedJ (chooseParameter x) := by
  unfold chooseParameter
  split_ifs with h
  · exact ⟨h,hx1,rfl⟩
  · exact ⟨by linarith, by intro hh; apply hx0; linarith, switch_identity x⟩
end
end ArithCoh.Parshin.CianiFullThickness
