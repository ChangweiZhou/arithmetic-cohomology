module
public import RequestProject.Parshin.PrymPair.Determinant
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymPair
variable {R : Type*} [CommRing R]

/-- Actual rank-two symmetric square transformation, in u²,uv,v² order. -/
def symmetricSquare (a b c d : R) : Matrix (Fin 3) (Fin 3) R :=
  !![a^2,a*b,b^2; 2*a*c,a*d+b*c,2*b*d; c^2,c*d,d^2]

theorem symmetric_square_character (a b c d : R) :
    (symmetricSquare a b c d).det=(a*d-b*c)^3 := by
  simp [symmetricSquare,Matrix.det_fin_three]; ring

theorem joint_scale (M : Matrix (Fin 6) (Fin 6) R) (u v : R) :
    (M*Matrix.diagonal (![u,u,u,v,v,v] : Fin 6 → R)).det = M.det*u^3*v^3 := by
  rw [Matrix.det_mul,Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]; ring

theorem rank_independent_of_square_trivializations {K : Type*} [Field K]
    (M : Matrix (Fin 6) (Fin 6) K) {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    (M*Matrix.diagonal (![u,u,u,v,v,v] : Fin 6 → K)).det ≠ 0 ↔ M.det ≠ 0 := by
  rw [joint_scale]
  simp [hu,hv]

def grrCoefficient (m : ℚ) := m^2/2-m/2+1/12

theorem grr_coefficients : grrCoefficient 1=1/12 ∧ grrCoefficient 2=13/12 := by
  norm_num [grrCoefficient]

/-- Rational Chow/Picard class arithmetic after smooth GRR. This is not
an integral or metrized line-bundle isomorphism. -/
theorem rational_determinant_class {L : Type*} [AddCommGroup L]
    {lam lam2 lamEta lamXi : L} (h2 : lam2=13 • lam) (hη : lamEta=lam) (hξ : lamXi=lam) :
    lam2-3 • lamEta-3 • lamXi=7 • lam := by rw [h2,hη,hξ]; abel

/-- Specified source and target frames determine the determinant section
coordinate, rather than an unexplained scalar of the same class. -/
theorem section_coordinate {R : Type*} [CommRing R] (a : Fin 8 → R) :
    (branchMatrix a).det = branchDet a := seven_factor_determinant a
end ArithCoh.Parshin.PrymPair
