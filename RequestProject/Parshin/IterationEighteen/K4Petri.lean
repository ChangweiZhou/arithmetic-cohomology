import RequestProject.Parshin.IterationEighteen.PetriBasis
import RequestProject.Parshin.IterationEighteen.K4Quartic

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace ArithCoh.Parshin.IterationEighteen
variable {R : Type*} [CommRing R]

theorem actual_k4_homogeneous :
    (actualK4Polynomial: MvPolynomial (Fin 3) R).IsHomogeneous 4 := by
  have hx (i : Fin 3) : (X i: MvPolynomial (Fin 3) R).IsHomogeneous 1 := isHomogeneous_X R i
  have hm : ((X 0: MvPolynomial (Fin 3) R)*X 1*X 2*(X 0+X 1+X 2)).IsHomogeneous 4 :=
    ((hx 0).mul (hx 1) |>.mul (hx 2)).mul ((hx 0).add (hx 1) |>.add (hx 2))
  have hf : ((X 0: MvPolynomial (Fin 3) R)^4+X 1^4+X 2^4).IsHomogeneous 4 :=
    ((isHomogeneous_X_pow (R := R) (0:Fin 3) 4).add
      (isHomogeneous_X_pow (1:Fin 3) 4)).add (isHomogeneous_X_pow (2:Fin 3) 4)
  exact hm.add (hf.C_mul 7)

theorem actual_k4_petri_injective :
    Function.Injective (quarticPetri (actualK4Polynomial: MvPolynomial (Fin 3) R)) :=
  quartic_petri_injective actual_k4_homogeneous

def actualK4QuadraticImageBasis :
    Module.Basis (Fin 6) R
      (LinearMap.range (quarticPetri (actualK4Polynomial: MvPolynomial (Fin 3) R))) :=
  integralQuarticImageBasis actual_k4_homogeneous

end ArithCoh.Parshin.IterationEighteen
