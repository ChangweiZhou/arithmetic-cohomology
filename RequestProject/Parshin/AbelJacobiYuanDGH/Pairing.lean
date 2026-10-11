module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.AbelJacobiYuanDGH
open scoped BigOperators

variable {V B : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B]

/-- A bilinear pairing on rational line classes. Instantiation by metrized Deligne
classes requires the geometric constructions; none are invented by this interface. -/
abbrev Pairing := V →ₗ[ℚ] V →ₗ[ℚ] B

theorem square_sub (p : Pairing (V := V) (B := B)) (d : ℚ) (x y : V) :
    p (d • x-y) (d • x-y) =
      d^2 • p x x-d • p x y-d • p y x+p y y := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  module

theorem square_add (p : Pairing (V := V) (B := B)) (x y : V) :
    p (x+y) (x+y) = p x x+p x y+p y x+p y y := by
  simp only [map_add, LinearMap.add_apply]
  abel

theorem square_polarization (p : Pairing (V := V) (B := B))
    (hsym : ∀ x y, p x y = p y x) (x y : V) :
    -p (x+y) (x+y)-(-p x x)-(-p y y) = (2:ℚ) • (-p x y) := by
  rw [square_add, hsym y x]
  module

theorem finite_pairing_expansion {I : Type*} [Fintype I]
    (p : Pairing (V := V) (B := B)) (s : I → V) (n m : I → ℚ) :
    p (∑ i, n i • s i) (∑ j, m j • s j) =
      ∑ i, ∑ j, (n i*m j) • p (s i) (s j) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem degree_zero_sum {I : Type*} [Fintype I]
    (deg : V →ₗ[ℚ] ℚ) (s : I → V) (n : I → ℚ)
    (hdeg : ∀ i, deg (s i) = 1) (hn : ∑ i, n i = 0) :
    deg (∑ i, n i • s i) = 0 := by
  simpa only [map_sum, map_smul, hdeg, smul_eq_mul, mul_one] using hn

/-- Full quadratic form before the diagonal/off-diagonal decomposition. -/
theorem zero_sum_theta_expansion {I : Type*} [Fintype I]
    (p : Pairing (V := V) (B := B)) (deg : V →ₗ[ℚ] ℚ)
    (theta : V → B) (s : I → V) (n : I → ℚ)
    (hdeg : ∀ i, deg (s i) = 1) (hn : ∑ i, n i = 0)
    (hPD : ∀ D, deg D = 0 → theta D = -p D D) :
    theta (∑ i, n i • s i) = -∑ i, ∑ j, (n i*n j) • p (s i) (s j) := by
  rw [hPD _ (degree_zero_sum deg s n hdeg hn), finite_pairing_expansion]

end ArithCoh.Parshin.AbelJacobiYuanDGH
