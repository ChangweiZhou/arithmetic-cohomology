import RequestProject.Parshin.IterationTwentyOne.CianiAlgebra

/-! Corrects a sign error in the supplied n=2 factorization. All identities
are actual polynomial identities; scheme adjunction is not inferred. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentySeven
open IterationTwentyOne
variable {R : Type*} [CommRing R]

theorem double_conic_two_factorization (x y z : R) :
    doubleConic 2 x y z = (y^2-(x+z)^2)*(y^2+(x-z)^2) := by
  unfold doubleConic
  ring

/-- The four linear factors exist after adjoining a square root of -1. -/
theorem double_conic_two_lines {i : R} (hi : i^2= -1) (x y z : R) :
    doubleConic 2 x y z =
      (y-(x+z))*(y+(x+z))*(y-i*(x-z))*(y+i*(x-z)) := by
  rw [double_conic_two_factorization]
  have h : (y-i*(x-z))*(y+i*(x-z))=y^2+(x-z)^2 := by
    calc
      _ = y^2-i^2*(x-z)^2 := by ring
      _ = _ := by rw [hi];ring
  linear_combination -(y^2-(x+z)^2)*h

theorem supplied_factorization_counterexample :
    doubleConic (2:ℤ) 1 0 0 ≠ ((0:ℤ)^2-(1+0)^2)*(0^2-(1-0)^2) := by
  norm_num [doubleConic]

/-- The polynomial is nonzero over every nontrivial coefficient ring,
independently of N. Flatness of its projective zero scheme is separate. -/
theorem double_conic_nonzero [Nontrivial R] (n : R) :
    (fun x y z : R => doubleConic n x y z) ≠ (fun _ _ _ => 0) := by
  intro h
  have hh := congrFun (congrFun (congrFun h 1) 0) 0
  simp [doubleConic] at hh

/-- Riemann--Hurwitz arithmetic obstruction: a nontrivial cover cannot stay
in genus three. The geometric formula is an explicit input. -/
theorem cover_genus_jump {g d ram : ℕ} (hd : 2≤d)
    (hRH : 2*g-2=4*d+ram) (hg : 1≤g) :
    5≤g ∧ (0<ram → 6≤g) := by omega

end ArithCoh.Parshin.IterationTwentySeven
