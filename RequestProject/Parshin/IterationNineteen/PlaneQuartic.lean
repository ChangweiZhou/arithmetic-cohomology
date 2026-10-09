import RequestProject.Parshin.IterationEighteen.QuadraticCoordinates
import RequestProject.Parshin.IterationThirteen.TransverseNode
import RequestProject.Parshin.IterationSixteen.FixedParameter

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace ArithCoh.Parshin.IterationNineteen
open IterationEighteen
variable {R : Type*} [CommRing R]

/-- All quartics in the actual pencil are homogeneous over every ring. -/
theorem pencil_homogeneous (t : R) :
    (IterationThirteen.smoothingPolynomial t).IsHomogeneous 4 := by
  have hx (i : Fin 3) : (X i: MvPolynomial (Fin 3) R).IsHomogeneous 1 := isHomogeneous_X R i
  have hfour (i : Fin 3) : (X i: MvPolynomial (Fin 3) R)^4 |>.IsHomogeneous 4 := isHomogeneous_X_pow i 4
  have hm : ((X 0: MvPolynomial (Fin 3) R)*X 1*X 2*(X 0+X 1+X 2)).IsHomogeneous 4 := by
    exact ((hx 0).mul (hx 1) |>.mul (hx 2)).mul ((hx 0).add (hx 1) |>.add (hx 2))
  have ht : ((C t*X 0^2*X 1^2):MvPolynomial (Fin 3) R).IsHomogeneous 4 := by
    simpa only [mul_assoc] using ((isHomogeneous_X_pow (R := R) (0:Fin 3) 2).mul
      (isHomogeneous_X_pow (R := R) (1:Fin 3) 2)).C_mul t
  unfold IterationThirteen.smoothingPolynomial IterationThirteen.nodePolynomial
  exact (((hfour 0).add (hfour 1) |>.add (hfour 2)).sub hm).add ht

/-- Entire pencil, over any commutative coefficient ring: genuine symmetric
quadratic multiplication injects into the homogeneous coordinate quotient. -/
theorem pencil_petri_injective (t : R) :
    Function.Injective (quarticPetri (IterationThirteen.smoothingPolynomial t)) :=
  quartic_petri_injective (pencil_homogeneous t)

def pencilIntegralQuadraticEquiv (t : R) :
    symmetricQuadraticSubmodule R ≃ₗ[R]
      LinearMap.range (quarticPetri (IterationThirteen.smoothingPolynomial t)) :=
  quarticPetriEquiv (pencil_homogeneous t)

/-- Characteristic two regression: the actual quotient still has six
independent quadratic coordinates, without division by 2. -/
theorem fixed_char_two_quadratic_injective :
    Function.Injective (fun a : Fin 6 → ZMod 2 =>
      Ideal.Quotient.mk (Ideal.span {IterationThirteen.smoothingPolynomial
        (IterationSixteen.parameter:ZMod 2)}) (quadraticPolynomial a)) :=
  quadratic_quotient_coordinates_injective (pencil_homogeneous _)

end ArithCoh.Parshin.IterationNineteen
