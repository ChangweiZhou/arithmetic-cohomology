import Mathlib.Tactic
import Mathlib.RingTheory.LocalRing.Basic

/-! Jacobian calculation for the actual eliminated chart equation.
This proves polynomial and field-point statements, not scheme smoothness. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.DoubleConicJacobian
variable {R : Type*} [CommRing R]
def equation (a y u : R) : R := u^2-1-(y^2+a*u)^4
def dy (a y u : R) : R := -8*y*(y^2+a*u)^3
def du (a y u : R) : R := 2*u-4*a*(y^2+a*u)^3
open Polynomial
def ySlice (a u : R) : R[X] := C (u^2-1)-(X^2+C (a*u))^4
def uSlice (a y : R) : R[X] := X^2-1-(C (y^2)+C a*X)^4
lemma ySlice_eval (a y u : R) : (ySlice a u).eval y=equation a y u := by
  simp [ySlice,equation]
lemma uSlice_eval (a y u : R) : (uSlice a y).eval u=equation a y u := by
  simp [uSlice,equation]
lemma actual_dy (a y u : R) : (ySlice a u).derivative.eval y=dy a y u := by
  unfold ySlice dy
  simp only [derivative_sub,derivative_add,derivative_mul,derivative_pow,derivative_C,derivative_X]
  simp <;> ring
lemma actual_du (a y u : R) : (uSlice a y).derivative.eval u=du a y u := by
  unfold uSlice du
  simp only [derivative_sub,derivative_add,derivative_mul,derivative_pow,derivative_C,derivative_X]
  simp <;> ring
/-- A parameter in the maximal ideal gives an invertible discriminant. -/
theorem discriminant_unit [IsLocalRing R] (a : R) (ha : ¬IsUnit a) :
    IsUnit (1-4*a^4) := by
  apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
  intro hh
  have hp : IsUnit ((4*a^3)*a) := by
    convert hh using 1 <;> ring
  exact ha (isUnit_of_mul_isUnit_right hp)

variable {k : Type*} [Field k]
/-- Complete classification of simultaneous zeros of the eliminated equation
and its actual two partials, with no nonzero-parameter assumption. -/
theorem singular_iff (a y u : k) (h2 : (2:k)≠0) :
    (equation a y u=0 ∧ dy a y u=0 ∧ du a y u=0) ↔
    (y=0 ∧ u^2=2 ∧ 4*a^4=1) := by
  have h8 : (8:k)≠0 := by
    rw [show (8:k)=2*2*2 by ring]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  constructor
  · rintro ⟨hg,hy,hu⟩
    have hz : y^2+a*u≠0 := by
      intro hz
      have hu0 : u=0 := by
        have hh : 2*u=0 := by simpa [du,hz] using hu
        exact (mul_eq_zero.mp hh).resolve_left h2
      dsimp [equation] at hg
      rw [hz,hu0] at hg
      norm_num at hg
    have hy0 : y=0 := by
      have hp : (-8:k)*(y*(y^2+a*u)^3)=0 := by
        simpa [dy,mul_assoc] using hy
      have hp' := (mul_eq_zero.mp hp).resolve_left (neg_ne_zero.mpr h8)
      exact (mul_eq_zero.mp hp').resolve_right (pow_ne_zero 3 hz)
    subst y
    have hu0 : u≠0 := by
      intro hh
      simp [equation,hh] at hg
    have hs : 2*a^4*u^2=1 := by
      have hp : (2*u)*(1-2*a^4*u^2)=0 := by
        dsimp [du] at hu
        linear_combination hu
      have hp' := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero h2 hu0)
      linear_combination -hp'
    have hu2 : u^2=2 := by
      dsimp [equation] at hg
      linear_combination 2*hg+u^2*hs
    refine ⟨rfl,hu2,?_⟩
    linear_combination hs-2*a^4*hu2
  · rintro ⟨rfl,hu2,ha4⟩
    refine ⟨?_,by simp [dy],?_⟩
    · dsimp [equation]
      linear_combination (1-a^4*(u^2+2))*hu2-ha4
    · dsimp [du]
      linear_combination -4*a^4*u*hu2-2*u*ha4
/-- In particular the parameter-zero special fibre has no Jacobian zero. -/
theorem special_fibre_nonsingular (y u : k) (h2 : (2:k)≠0)
    (hg : equation 0 y u=0) : dy 0 y u≠0 ∨ du 0 y u≠0 := by
  by_contra h
  push_neg at h
  have hh := ((singular_iff 0 y u h2).mp ⟨hg,h.1,h.2⟩).2.2
  norm_num at hh
/-- The discriminant condition excludes simultaneous vanishing of the partials. -/
theorem discriminant_nonsingular (a y u : k) (h2 : (2:k)≠0)
    (ha : 4*a^4≠1) (hg : equation a y u=0) : dy a y u≠0 ∨ du a y u≠0 := by
  by_contra h
  push_neg at h
  exact ha (((singular_iff a y u h2).mp ⟨hg,h.1,h.2⟩).2.2)
/-- An invertible discriminant excludes every field-valued Jacobian zero.
This quantifies over residue fields too; no geometric smoothness is asserted. -/
theorem field_image_nonsingular (a : R) (h2 : IsUnit (2:R))
    (ha : IsUnit (1-4*a^4)) (φ : R →+* k) (y u : k)
    (hg : equation (φ a) y u=0) : dy (φ a) y u≠0 ∨ du (φ a) y u≠0 := by
  have hk2 : (2:k)≠0 := by
    have hh := (h2.map φ).ne_zero
    change φ (2:R) ≠ 0 at hh
    simpa only [map_ofNat] using hh
  have hk : 4*(φ a)^4≠1 := by
    intro hh
    have hn := (ha.map φ).ne_zero
    apply hn
    simp only [map_sub,map_one,map_mul,map_ofNat,map_pow]
    rw [hh,sub_self]
  exact discriminant_nonsingular (φ a) y u hk2 hk hg

end ArithCoh.Parshin.DoubleConicJacobian
