module
public import Mathlib.Tactic
public import Mathlib.RingTheory.AdjoinRoot
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.OddCompensation
open Polynomial

variable {R : Type*} [CommRing R]
def planeEquation (a y z : R) : R := (z-y^2)^2-a^2*(1+z^4)
def planeFy (y z : R) : R := -4*y*(z-y^2)
def planeFz (a y z : R) : R := 2*(z-y^2)-4*a^2*z^3
def planeFyy (y z : R) : R := -4*z+12*y^2
def planeFzz (a z : R) : R := 2-12*a^2*z^2
def planeFyz (y : R) : R := -4*y

/-- Critical value in denominator-free form, hence valid over any ring. -/
theorem critical_value (a z : R) (h : 2*a^2*z^2 = 1) :
    4*a^2*planeEquation a 0 z = 1-4*a^4 := by
  unfold planeEquation
  have hsq := congrArg (fun x : R => x^2) h
  linear_combination 2*h-hsq

theorem critical_gradient (a z : R) (h : 2*a^2*z^2 = 1) :
    planeFy 0 z = 0 ∧ planeFz a 0 z = 0 := by
  constructor
  · simp [planeFy]
  · have hz := congrArg (fun x : R => 2*z*x) h
    dsimp [planeFz]
    linear_combination -hz

theorem critical_hessian (a z : R) (h : 2*a^2*z^2 = 1) :
    planeFyy 0 z = -4*z ∧ planeFzz a z = -4 ∧ planeFyz (0:R) = 0 ∧
    planeFyy 0 z * planeFzz a z - planeFyz (0:R)^2 = 16*z := by
  have hzz : planeFzz a z = -4 := by
    unfold planeFzz
    linear_combination -6*h
  simp [planeFyy, planeFyz, hzz]
  ring

/-- Nonzero Hessian in every odd-characteristic field, including characteristic 3.
This is a Jacobian certificate, not a formal-Morse/stable-model theorem. -/
theorem critical_hessian_nonzero {K : Type*} [Field K] (a z : K)
    (h : 2*a^2*z^2 = 1) (h2 : (2:K) ≠ 0) : 16*z ≠ 0 := by
  have hz : z ≠ 0 := by intro hz; simp [hz] at h
  have h16 : (16:K) ≠ 0 := by
    have : (2:K)^4 ≠ 0 := pow_ne_zero _ h2
    norm_num at this ⊢
    exact this
  exact mul_ne_zero h16 hz

theorem weighted_hyperelliptic_jacobian {K : Type*} [Field K]
    (u y : K) (h : u^2 = 1+y^8) (h2 : (2:K) ≠ 0) :
    2*u ≠ 0 ∨ 8*y^7 ≠ 0 := by
  by_cases hu : u = 0
  · right
    have hy : y ≠ 0 := by intro hy; simp [hu, hy] at h
    have h8 : (8:K) ≠ 0 := by
      convert pow_ne_zero 3 h2 using 1 <;> norm_num
    exact mul_ne_zero h8 (pow_ne_zero _ hy)
  · exact Or.inl (mul_ne_zero h2 hu)

theorem infinity_fermat_jacobian {K : Type*} [Field K]
    (x z t : K) (hne : x ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) (h2 : (2:K) ≠ 0) :
    4*x^3 ≠ 0 ∨ 4*z^3 ≠ 0 ∨ 4*t^3 ≠ 0 := by
  have h4 : (4:K) ≠ 0 := by convert pow_ne_zero 2 h2 using 1 <;> norm_num
  rcases hne with hx | hz | ht
  · exact Or.inl (mul_ne_zero h4 (pow_ne_zero _ hx))
  · exact Or.inr (Or.inl (mul_ne_zero h4 (pow_ne_zero _ hz)))
  · exact Or.inr (Or.inr (mul_ne_zero h4 (pow_ne_zero _ ht)))

theorem denominator_change (b x z t : R) :
    (b*x*z-t^2)^2-(x^4+z^4) = t^4-2*b*x*z*t^2+b^2*x^2*z^2-x^4-z^4 := by ring

/-- The characteristic-two obstruction is an actual nonzero nilpotent in a
monic polynomial quotient. It is not inferred merely from a squared equation. -/
theorem monic_square_nilpotent [Nontrivial R] (c : R) :
    let f : R[X] := (Polynomial.X+Polynomial.C c)^2
    ∃ e : AdjoinRoot f, e ≠ 0 ∧ e^2 = 0 := by
  dsimp
  let g : R[X] := Polynomial.X+Polynomial.C c
  have hg : g.Monic := Polynomial.monic_X_add_C c
  have hd : g.natDegree = 1 := Polynomial.natDegree_X_add_C c
  have hne : AdjoinRoot.mk (g^2) g ≠ 0 :=
    AdjoinRoot.mk_ne_zero_of_natDegree_lt (hg.pow 2) hg.ne_zero (by
      rw [Polynomial.natDegree_pow' (by simp [hg]), hd]; norm_num)
  refine ⟨AdjoinRoot.mk (g^2) g, hne, ?_⟩
  rw [← map_pow]
  exact AdjoinRoot.mk_self

/-- The fourth-power infinity equation also has a nonzero square-zero element. -/
theorem monic_fourth_nilpotent [Nontrivial R] (c : R) :
    let f : R[X] := (Polynomial.X+Polynomial.C c)^4
    ∃ e : AdjoinRoot f, e ≠ 0 ∧ e^2 = 0 := by
  dsimp
  let g : R[X] := Polynomial.X+Polynomial.C c
  have hg : g.Monic := Polynomial.monic_X_add_C c
  have hd : g.natDegree = 1 := Polynomial.natDegree_X_add_C c
  have hne : AdjoinRoot.mk (g^4) (g^2) ≠ 0 :=
    AdjoinRoot.mk_ne_zero_of_natDegree_lt (hg.pow 4) (hg.pow 2).ne_zero (by
      rw [Polynomial.natDegree_pow' (by simp [hg]), Polynomial.natDegree_pow' (by simp [hg]), hd]; norm_num)
  refine ⟨AdjoinRoot.mk (g^4) (g^2), hne, ?_⟩
  rw [← map_pow, ← pow_mul]
  norm_num
  exact AdjoinRoot.mk_self

/-- Characteristic-two polynomial identities behind the two quotient obstructions. -/
theorem char_two_weighted [CharP R 2] (u x z : R) :
    u^2-x^4-z^4 = (u+(x+z)^2)^2 := by
  have h2 : (2:R) = 0 := CharP.cast_eq_zero R 2
  have h4 : (4:R) = 0 := by linear_combination 2*h2
  have h6 : (6:R) = 0 := by linear_combination 3*h2
  ring_nf
  simp [h2, h4, h6]
  linear_combination -(x^4+z^4)*h2

theorem char_two_infinity [CharP R 2] (t x z : R) :
    t^4-x^4-z^4 = (t+x+z)^4 := by
  have h2 : (2:R) = 0 := CharP.cast_eq_zero R 2
  have h4 : (4:R) = 0 := by linear_combination 2*h2
  have h6 : (6:R) = 0 := by linear_combination 3*h2
  have h12 : (12:R) = 0 := by linear_combination 6*h2
  ring_nf
  simp [h2, h4, h6, h12]
  linear_combination -(x^4+z^4)*h2

def planeInY (a z : R) : R[X] := (C z-X^2)^2-C (a^2)*(1+C (z^4))
def planeInZ (a y : R) : R[X] := (X-C (y^2))^2-C (a^2)*(1+X^4)

theorem planeInY_eval (a y z : R) : (planeInY a z).eval y = planeEquation a y z := by
  simp [planeInY, planeEquation]

theorem planeInZ_eval (a y z : R) : (planeInZ a y).eval z = planeEquation a y z := by
  simp [planeInZ, planeEquation]

theorem planeInY_derivative (a y z : R) :
    (planeInY a z).derivative.eval y = planeFy y z := by
  simp [planeInY, planeFy, Polynomial.derivative_pow]
  ring

theorem planeInZ_derivative (a y z : R) :
    (planeInZ a y).derivative.eval z = planeFz a y z := by
  simp [planeInZ, planeFz, Polynomial.derivative_pow]
  ring

theorem planeInY_second_derivative (a y z : R) :
    (planeInY a z).derivative.derivative.eval y = planeFyy y z := by
  simp [planeInY, planeFyy, Polynomial.derivative_pow]
  ring

theorem planeInZ_second_derivative (a y z : R) :
    (planeInZ a y).derivative.derivative.eval z = planeFzz a z := by
  simp [planeInZ, planeFzz, Polynomial.derivative_pow]
  ring

theorem monic_square_not_reduced [Nontrivial R] (c : R) :
    ¬ IsReduced (AdjoinRoot ((X+C c)^2 : R[X])) := by
  intro hr
  letI := hr
  obtain ⟨e, he, he2⟩ := monic_square_nilpotent c
  exact he (IsNilpotent.eq_zero ⟨2, he2⟩)

theorem monic_fourth_not_reduced [Nontrivial R] (c : R) :
    ¬ IsReduced (AdjoinRoot ((X+C c)^4 : R[X])) := by
  intro hr
  letI := hr
  obtain ⟨e, he, he2⟩ := monic_fourth_nilpotent c
  exact he (IsNilpotent.eq_zero ⟨2, he2⟩)

theorem weighted_polynomial_char_two [CharP R 2] (x z : R) :
    (X^2-C (x^4+z^4) : R[X]) = (X+C ((x+z)^2))^2 := by
  have h := char_two_weighted (R := R[X]) X (C x) (C z)
  simpa only [map_add, map_pow, map_sub, sub_add_eq_sub_sub] using h

theorem infinity_polynomial_char_two [CharP R 2] (x z : R) :
    (X^4-C (x^4+z^4) : R[X]) = (X+C (x+z))^4 := by
  have h := char_two_infinity (R := R[X]) X (C x) (C z)
  simpa only [map_add, map_pow, sub_add_eq_sub_sub, add_assoc] using h

theorem infinity_chart_not_reduced [Nontrivial R] [CharP R 2] (x z : R) :
    ¬ IsReduced (AdjoinRoot (X^4-C (x^4+z^4) : R[X])) := by
  rw [infinity_polynomial_char_two]
  exact monic_fourth_not_reduced _

end ArithCoh.Parshin.OddCompensation
