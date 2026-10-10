import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
namespace ArithCoh.Parshin.DyadicHodgeCompactness

/-- Denominator-free equality of the original and rescaled quartics. -/
theorem rescaled_quartic_identity {K : Type*} [CommRing K]
    (a nu z y : K) (h : a*nu^2=1) :
    nu^4*((z-y^2)^2-a^2*(1+z^4)) =
      (nu^2*z-(nu*y)^2)^2-(1+z^4) := by
  have hh : a^2*nu^4=1 := by
    calc
      a^2*nu^4 = (a*nu^2)^2 := by ring
      _ = 1 := by rw [h]; ring
  linear_combination -(1+z^4)*hh

/-- The corresponding partial-derivative coefficient equality. -/
theorem rescaled_partial_identity {K : Type*} [CommRing K]
    (a nu z y : K) (h : a*nu^2=1) :
    nu^4*(2*(z-y^2)-4*a^2*z^3) =
      2*nu^2*(nu^2*z-(nu*y)^2)-4*z^3 := by
  have hh : a^2*nu^4=1 := by
    calc
      a^2*nu^4 = (a*nu^2)^2 := by ring
      _ = 1 := by rw [h]; ring
  linear_combination -4*z^3*hh

/-- Relation between the two forms of the infinity-chart discriminant. -/
theorem infinity_discriminant_identity {K : Type*} [CommRing K]
    (nu t : K) (h : nu^2=2*t^2) : nu^8-4 = 4*(4*t^8-1) := by
  have hh := congrArg (fun x : K => x^4) h
  linear_combination hh

/-- The rank-three diagonal frame change has determinant nu squared.
Identification of these coordinates with actual canonical forms is separate. -/
theorem frame_transition_determinant {K : Type*} [CommRing K] (nu : K) :
    Matrix.det (Matrix.diagonal ![nu, 1, nu]) = nu^2 := by
  rw [Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]
  ring

end ArithCoh.Parshin.DyadicHodgeCompactness
