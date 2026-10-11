import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.PicardXLE
variable {R : Type*} [CommRing R]

def oldX (l X : R) : R := -1+l^3*X
def oldY (l a X W : R) : R := a+l^4*W-l^3*X

/-- Integral numerator of the new equation. The potentially fractional
coefficient has been cleared, rather than silently assumed integral. -/
def clearedWild (l a X W : R) : R :=
  l*(W^3-X^4+a^2*W)+(1-a^2)*X+l^3*(a-2)*X^2-
    2*a*l^4*X*W+a*l^5*W^2+l^6*X^3+l^7*X^2*W-l^8*X*W^2

theorem wild_coordinate_identity (l a X W : R) (hl : l^8=3) :
    l*((oldY l a X W)^3-(oldX l X)^4-oldX l X-a^3)=
      l^12*clearedWild l a X W := by
  unfold oldX oldY clearedWild
  linear_combination
    (l^12*W^2*X-l^11*W*X^2-l^10*X^3-l^9*W^2*a+
      2*l^8*W*X*a+l^7*(-X^2*a+2*X^2)-l^5*W*a^2+
      l^4*(X*a^2-X))*hl

/-- Full homogeneous candidate, with the sole divided coefficient b explicit. -/
def wildHomogeneous (l a b X W T : R) : R :=
  W^3*T-X^4+a^2*W*T^3+b*X*T^3+l^2*(a-2)*X^2*T^2-
    2*a*l^3*X*W*T^2+a*l^4*W^2*T^2+l^5*X^3*T+
    l^6*X^2*W*T-l^7*X*W^2*T

theorem cleared_homogeneous_affine (l a b X W : R) (hb : l*b=1-a^2) :
    l*wildHomogeneous l a b X W 1=clearedWild l a X W := by
  unfold wildHomogeneous clearedWild
  linear_combination X*hb

theorem cube_residue_identity (a c : R) (hc : c^2=1) :
    (a-c)^3=a^3-c-3*a*c*(a-c) := by
  linear_combination -c*hc

/-- Reduction of the actual homogeneous candidate, including infinity. -/
theorem wild_homogeneous_reduction (a X W T : R) (ha : a^2=1) :
    wildHomogeneous 0 a 0 X W T=W^3*T+W*T^3-X^4 := by
  simp [wildHomogeneous,ha]
  ring

section Field
variable {K : Type*} [Field K]

/-- Actual invertible generic affine change of coordinates. -/
def wildCoordinates (l a : K) (hl : l≠0) : (K×K) ≃ (K×K) where
  toFun p := (oldX l p.1,oldY l a p.1 p.2)
  invFun p := ((p.1+1)/l^3,(p.2-a+p.1+1)/l^4)
  left_inv := by
    intro p
    apply Prod.ext <;> simp only [oldX,oldY]
    all_goals field_simp [hl]
    all_goals ring
  right_inv := by
    intro p
    apply Prod.ext <;> simp only [oldX,oldY]
    all_goals field_simp [hl]
    all_goals ring

/-- The coordinate map identifies the actual affine equations, not only the
formal coefficient frames. Integrality of b is a separate local-ring problem. -/
theorem affine_equation_equivalence (l a b X W : K) (hl : l^8=3)
    (hl0 : l≠0) (hb : l*b=1-a^2) :
    (oldY l a X W)^3-(oldX l X)^4-oldX l X-a^3=0 ↔
      wildHomogeneous l a b X W 1=0 := by
  have he := wild_coordinate_identity l a X W hl
  rw [← cleared_homogeneous_affine l a b X W hb] at he
  constructor
  · intro h
    rw [h,mul_zero] at he
    have hh : (l^12*l)*wildHomogeneous l a b X W 1=0 := by
      simpa only [mul_assoc] using he.symm
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (pow_ne_zero _ hl0) hl0)
  · intro h
    rw [h,mul_zero,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hl0
end Field

end ArithCoh.Parshin.PicardXLE
