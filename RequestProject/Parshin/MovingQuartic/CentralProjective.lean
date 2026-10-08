import RequestProject.Parshin.MovingQuartic.CentralSingular

/-! Complete homogeneous Jacobian classification of the c=2 central
quartic, including its previously missing point at infinity. The Hessian
tests concern actual chart polynomials. Formal scheme stability and the
local smoothing thickness remain separate geometric results. -/
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.MovingQuartic
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

def centralHomogeneous (x y z : K) : K :=
  (x^2+z^2)^2+2*x*z*y^2

theorem central_homogeneous_Zchart (x y : K) :
    centralHomogeneous x y 1 = (row (infinityQuartic (0 : K) 2) y).eval x := by
  rw [central_slice, centralX_value]
  unfold centralHomogeneous
  ring

def homogeneousXSlice (y z : K) : Polynomial K :=
  X^4+C (2*z^2)*X^2+C (z^4)+C (2*z*y^2)*X

def homogeneousYSlice (x z : K) : Polynomial K :=
  C ((x^2+z^2)^2)+C (2*x*z)*X^2

theorem homogeneousX_value (x y z : K) :
    (homogeneousXSlice y z).eval x = centralHomogeneous x y z := by
  simp [homogeneousXSlice, centralHomogeneous]; ring

theorem homogeneousY_value (x y z : K) :
    (homogeneousYSlice x z).eval y = centralHomogeneous x y z := by
  simp [homogeneousYSlice, centralHomogeneous]

theorem homogeneousX_derivative (x y z : K) :
    (homogeneousXSlice y z).derivative.eval x =
      4*x*(x^2+z^2)+2*z*y^2 := by
  simp [homogeneousXSlice, derivative_mul, derivative_pow]; ring

theorem homogeneousY_derivative (x y z : K) :
    (homogeneousYSlice x z).derivative.eval y = 4*x*z*y := by
  simp [homogeneousYSlice, derivative_mul, derivative_pow]; ring

def centralProjectiveSingular (x y z : K) : Prop :=
  (x≠0 ∨ y≠0 ∨ z≠0) ∧ centralHomogeneous x y z=0 ∧
    (homogeneousXSlice y z).derivative.eval x=0 ∧
    (homogeneousYSlice x z).derivative.eval y=0 ∧
    (homogeneousXSlice y x).derivative.eval z=0

/-- All nonzero homogeneous Jacobian zeros, over every characteristic-zero
field. The first component is [0:1:0]; the second becomes the two finite
points x²=-1 over a splitting field. -/
theorem centralProjectiveSingular_iff (x y z : K) :
    centralProjectiveSingular x y z ↔
      (x=0 ∧ z=0 ∧ y≠0) ∨ (y=0 ∧ x^2= -z^2 ∧ z≠0) := by
  rw [centralProjectiveSingular, centralHomogeneous,
    homogeneousX_derivative, homogeneousY_derivative, homogeneousX_derivative]
  constructor
  · rintro ⟨hne, h0, hx, hy, hz⟩
    by_cases hyo : y=0
    · subst y
      have hs : (x^2+z^2)^2=0 := by simpa using h0
      have hs0 : x^2+z^2=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp hs
      have hzo : z≠0 := by
        intro h
        subst z
        have hxo : x=0 := by simpa using hs0
        simp [hxo] at hne
      exact Or.inr ⟨rfl, by linear_combination hs0, hzo⟩
    · have hprod : x*z=0 := by
        have hh : (4 : K)*(x*z)*y=0 := by linear_combination hy
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hyo)).resolve_left
          (by norm_num)
      have hs : (x^2+z^2)^2=0 := by
        simpa [show 2*x*z*y^2=0 by rw [show 2*x*z=2*(x*z) by ring, hprod]; ring] using h0
      have hs0 := (pow_eq_zero_iff (by decide : 2≠0)).mp hs
      rcases mul_eq_zero.mp hprod with hxo | hzo
      · subst x
        have hzo : z=0 := by simpa using hs0
        exact Or.inl ⟨rfl, hzo, hyo⟩
      · subst z
        have hxo : x=0 := by simpa using hs0
        exact Or.inl ⟨hxo, rfl, hyo⟩
  · rintro (⟨rfl,rfl,hy⟩ | ⟨rfl,hs,hz⟩)
    · simp [hy]
    · have he : x^2+z^2=0 := by linear_combination hs
      have he' : z^2+x^2=0 := by linear_combination hs
      simp [hz, he, he']

def centralInfinityXSlice (z : K) : Polynomial K := homogeneousXSlice 1 z
def centralInfinityZSlice (x : K) : Polynomial K := homogeneousXSlice 1 x

def centralInfinityHessian (x z : K) : K :=
  (centralInfinityXSlice z).derivative.derivative.eval x *
    (centralInfinityZSlice x).derivative.derivative.eval z - (8*x*z+2)^2

theorem central_infinity_Hessian :
    centralInfinityHessian (0 : K) 0 = -4 ∧ centralInfinityHessian (0 : K) 0 ≠ 0 := by
  norm_num [centralInfinityHessian, centralInfinityXSlice, centralInfinityZSlice,
    homogeneousXSlice, derivative_mul, derivative_pow]

theorem central_infinity_chart_unique (x z : K) :
    centralProjectiveSingular x 1 z ↔ x=0 ∧ z=0 := by
  rw [centralProjectiveSingular_iff]
  simp

theorem central_finite_chart (x y : K) :
    centralProjectiveSingular x y 1 ↔ y=0 ∧ x^2= -1 := by
  rw [centralProjectiveSingular_iff]
  simp

end ArithCoh.Parshin.MovingQuartic
