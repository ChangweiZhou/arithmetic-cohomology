import Mathlib.Tactic
import Mathlib.FieldTheory.IsAlgClosed.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.DoubleConicCompensation
variable {k : Type*} [Field k]
def equation (a y z : k) := (z-y^2)^2-a^2*(1+z^4)
def dy (a y z : k) := -4*y*(z-y^2)
def dz (a y z : k) := 2*(z-y^2)-4*a^2*z^3
open Polynomial
/-- Polynomial restrictions used to compute the two actual partials. -/
def ySlice (a z : k) : k[X] := (C z-X^2)^2-C (a^2)*(1+C (z^4))
def zSlice (a y : k) : k[X] := (X-C (y^2))^2-C (a^2)*(1+X^4)
lemma ySlice_eval (a y z : k) : (ySlice a z).eval y=equation a y z := by
  simp [ySlice,equation]
lemma zSlice_eval (a y z : k) : (zSlice a y).eval z=equation a y z := by
  simp [zSlice,equation]
lemma actual_dy (a y z : k) : (ySlice a z).derivative.eval y=dy a y z := by
  unfold ySlice dy
  simp only [derivative_sub,derivative_add,derivative_mul,derivative_pow,derivative_C,derivative_X]
  simp <;> ring
lemma actual_dz (a y z : k) : (zSlice a y).derivative.eval z=dz a y z := by
  unfold zSlice dz
  simp only [derivative_sub,derivative_add,derivative_mul,derivative_pow,derivative_C,derivative_X]
  simp <;> ring
/-- Classification of all singular points in the actual X=1 polynomial
chart, over every field of odd characteristic and every nonzero parameter. -/
theorem singular_iff (a y z : k) (ha : a≠0) (h2 : (2:k)≠0) :
    (equation a y z=0 ∧ dy a y z=0 ∧ dz a y z=0) ↔
      (y=0 ∧ 2*a^2*z^2=1 ∧ 4*a^4=1) := by
  have h4 : (4:k)≠0 := by
    rw [show (4:k)=2*2 by ring]
    exact mul_ne_zero h2 h2
  constructor
  · rintro ⟨hf,hy,hz⟩
    have hyp : y*(z-y^2)=0 := by
      apply (mul_eq_zero.mp (show (-4:k)*(y*(z-y^2))=0 by
        simpa [dy,mul_assoc] using hy)).resolve_left (neg_ne_zero.mpr h4)
    have hy0 : y=0 := by
      rcases mul_eq_zero.mp hyp with h | h
      · exact h
      · have hzz : z=y^2 := sub_eq_zero.mp h
        have hz0 : z=0 := by
          have hh : (-4*a^2)*z^3=0 := by simpa [dz,hzz] using hz
          have hp := (mul_eq_zero.mp hh).resolve_left
            (mul_ne_zero (neg_ne_zero.mpr h4) (pow_ne_zero 2 ha))
          exact eq_zero_of_pow_eq_zero hp
        have hy2 : y^2=0 := by rw [←hzz,hz0]
        have hh : a^2=0 := by simpa [equation,hz0,hy2] using hf
        exact False.elim (ha (eq_zero_of_pow_eq_zero hh))
    subst y
    have hz0 : z≠0 := by
      intro hz0
      have hh : a^2=0 := by simpa [equation,hz0] using hf
      exact ha (eq_zero_of_pow_eq_zero hh)
    have hs : 2*a^2*z^2=1 := by
      have hh : (2*z)*(1-2*a^2*z^2)=0 := by
        dsimp [dz] at hz
        linear_combination hz
      have hh' := (mul_eq_zero.mp hh).resolve_left (mul_ne_zero h2 hz0)
      linear_combination -hh'
    refine ⟨rfl,hs,?_⟩
    dsimp [equation] at hf
    linear_combination -4*a^2*hf-(2*a^2*z^2-1)*hs
  · rintro ⟨rfl,hs,ha4⟩
    refine ⟨?_,by simp [dy],?_⟩
    · have hh : (4*a^2)*equation a 0 z=0 := by
        dsimp [equation]
        linear_combination (1-2*a^2*z^2)*hs-ha4
      exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero h4 (pow_ne_zero 2 ha))
    · dsimp [dz]
      linear_combination -2*z*hs

/-- Over an algebraically closed odd-characteristic field the actual
singular locus of this chart consists of exactly the two displayed points. -/
theorem two_singular_points [IsAlgClosed k] (a : k) (ha : a≠0)
    (h2 : (2:k)≠0) (hA : 4*a^4=1) :
    ∃ z : k, z≠-z ∧ ∀ y w : k,
      (equation a y w=0 ∧ dy a y w=0 ∧ dz a y w=0) ↔
        (y=0 ∧ (w=z ∨ w=-z)) := by
  have hn : 2*a^2≠0 := mul_ne_zero h2 (pow_ne_zero 2 ha)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((2*a^2)⁻¹) (by decide : 0<2)
  have hs : 2*a^2*z^2=1 := by rw [hz,mul_inv_cancel₀ hn]
  have hz0 : z≠0 := by intro h; simp [h] at hs
  refine ⟨z,?_,?_⟩
  · intro h
    have hh : 2*z=0 := by linear_combination h
    exact hz0 ((mul_eq_zero.mp hh).resolve_left h2)
  · intro y w
    rw [singular_iff a y w ha h2]
    constructor
    · rintro ⟨hy,hw,_⟩
      refine ⟨hy,?_⟩
      have he : w^2=z^2 := mul_left_cancel₀ hn (hw.trans hs.symm)
      exact sq_eq_sq_iff_eq_or_eq_neg.mp he
    · rintro ⟨hy,hw⟩
      refine ⟨hy,?_,hA⟩
      rcases hw with rfl | rfl
      · exact hs
      · simpa using hs

lemma singular_hessian (a z : k) (ha : a≠0) (h2 : (2:k)≠0)
    (hs : 2*a^2*z^2=1) :
    (2-12*a^2*z^2=-4) ∧ (-4*z≠0) ∧ (-4:k)≠0 := by
  have h4 : (4:k)≠0 := by rw [show (4:k)=2*2 by ring]; exact mul_ne_zero h2 h2
  have hz : z≠0 := by intro h; simp [h] at hs
  refine ⟨?_,mul_ne_zero (neg_ne_zero.mpr h4) hz,neg_ne_zero.mpr h4⟩
  linear_combination -6*hs

/-- Universal exact local expansion, before any formal coordinate change. -/
lemma expansion (a y z v : k) : equation a y (z+v) =
    equation a 0 z+(2*z-4*a^2*z^3)*v+(1-6*a^2*z^2)*v^2-
      4*a^2*z*v^3-a^2*v^4-2*z*y^2-2*v*y^2+y^4 := by
  dsimp [equation]
  ring
/-- The critical-center expansion has a nondegenerate quadratic part. -/
lemma centered_expansion (a y z v : k) (hs : 2*a^2*z^2=1) :
    equation a y (z+v)=equation a 0 z-2*v^2-
      4*a^2*z*v^3-a^2*v^4-2*z*y^2-2*v*y^2+y^4 := by
  rw [expansion]
  linear_combination (-2*z*v-3*v^2)*hs
lemma center_parameter (a z : k) (hs : 2*a^2*z^2=1) :
    4*a^2*equation a 0 z=1-4*a^4 := by
  dsimp [equation]
  linear_combination (1-2*a^2*z^2)*hs
/-- Smooth-chart Jacobian check for the special double-conic fiber. -/
lemma special_chart_jacobian (y u : k) (h2 : (2:k)≠0) :
    ¬(u^2=1+y^8 ∧ 2*u=0 ∧ 8*y^7=0) := by
  rintro ⟨h,hu,hy⟩
  have hu0 := (mul_eq_zero.mp hu).resolve_left h2
  have h8 : (8:k)≠0 := by
    rw [show (8:k)=2*2*2 by ring]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hy0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy).resolve_left h8)
  simp [hu0,hy0] at h
end ArithCoh.Parshin.DoubleConicCompensation
