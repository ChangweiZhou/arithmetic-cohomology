import RequestProject.Parshin.PicardXLD.MainCoverBasis

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLD
variable {k : Type*} [Field k]
open Polynomial

/-- The actual quadratic on the z-line, rather than an unspecified scalar H. -/
def mainQuadratic (alpha beta : k) : k[X] := X^2+C alpha*X+C beta

lemma mainQuadratic_ne_zero (alpha beta : k) : mainQuadratic alpha beta≠0 := by
  have h2 : (mainQuadratic alpha beta).coeff 2=1 := by simp [mainQuadratic]
  intro h
  rw [h,coeff_zero] at h2
  exact one_ne_zero h2.symm

abbrev MainCoefficientField (k : Type*) [Field k] := FractionRing k[X]

lemma generic_polynomial_ne_zero (p : k[X]) (hp : p≠0) :
    algebraMap k[X] (MainCoefficientField k) p≠0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective k[X] (MainCoefficientField k))).mpr hp

def genericPolynomialUnit (p : k[X]) (hp : p≠0) : (MainCoefficientField k)ˣ :=
  (isUnit_iff_ne_zero.mpr (generic_polynomial_ne_zero p hp)).unit

def genericZ : (MainCoefficientField k)ˣ := genericPolynomialUnit X X_ne_zero

def genericH (alpha beta : k) : (MainCoefficientField k)ˣ :=
  genericPolynomialUnit (mainQuadratic alpha beta) (mainQuadratic_ne_zero alpha beta)

/-- The actual cubic cover over the rational function field of the z-line. -/
abbrev GenericMainCover (alpha beta : k) :=
  MainCover (genericZ (k:=k):MainCoefficientField k) (genericH alpha beta:MainCoefficientField k)

/-- The two coefficient functions are independent in the actual generic
cubic cover algebra. Irreducibility, normalization, genus and geometric
holomorphicity are separate from this finite free algebra certificate. -/
theorem generic_main_coefficients_independent (alpha beta : k) :
    LinearIndependent (MainCoefficientField k)
      (mainCoefficients (genericZ (k:=k)) (genericH alpha beta)) :=
  main_coefficients_linearIndependent _ _

end ArithCoh.Parshin.PicardXLD
