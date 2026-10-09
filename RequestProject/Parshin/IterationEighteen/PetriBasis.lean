import RequestProject.Parshin.IterationEighteen.QuadraticCoordinates

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationEighteen
open MvPolynomial
variable {R : Type*} [CommRing R]

/-- Degree two in the actual symmetric algebra, identified linearly with
homogeneous quadratic polynomials; the inverse is constructed explicitly. -/
def symmetricQuadraticPolynomialEquiv :
    symmetricQuadraticSubmodule R ≃ₗ[R] homogeneousSubmodule (Fin 3) R 2 where
  toFun p := ⟨SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 3)) p.val,p.property⟩
  invFun p := ⟨(SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 3))).symm p.val,by
    change (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 3)))
      ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 3))).symm p.val)∈homogeneousSubmodule (Fin 3) R 2
    simpa using p.property⟩
  map_add' p q := by apply Subtype.ext;exact map_add _ _ _
  map_smul' r p := by apply Subtype.ext;exact map_smul _ _ _
  left_inv p := by apply Subtype.ext;exact AlgEquiv.symm_apply_apply _ _
  right_inv p := by apply Subtype.ext;exact AlgEquiv.apply_symm_apply _ _

def symmetricQuadraticCoordinates : (Fin 6 → R) ≃ₗ[R] symmetricQuadraticSubmodule R :=
  quadraticCoordinateEquiv.trans symmetricQuadraticPolynomialEquiv.symm

def integralSymmetricQuadraticBasis :
    Module.Basis (Fin 6) R (symmetricQuadraticSubmodule R) :=
  (Pi.basisFun R (Fin 6)).map symmetricQuadraticCoordinates

/-- A rank-six basis of the actual quadratic multiplication image in the
principal quotient. Its realization as pi_*omega² requires adjunction and
projective cohomology; those are not silently inferred here. -/
def integralQuarticImageBasis {F : MvPolynomial (Fin 3) R} (hF : F.IsHomogeneous 4) :
    Module.Basis (Fin 6) R (LinearMap.range (quarticPetri F)) :=
  integralSymmetricQuadraticBasis.map (quarticPetriEquiv hF)

theorem quartic_petri_actual_coordinates (F : MvPolynomial (Fin 3) R) (a : Fin 6 → R) :
    quarticPetri F (symmetricQuadraticCoordinates a)=
      Ideal.Quotient.mk (Ideal.span {F}) (quadraticPolynomial a) := by
  change (Ideal.Quotient.mk (Ideal.span {F}))
    ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 3)))
      ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 3))).symm (quadraticPolynomial a)))=_
  rw [AlgEquiv.apply_symm_apply]

/-- The quotient map and the free symmetric-algebra coordinates are
compatible with actual products of the three linear coordinate generators. -/
theorem quartic_petri_basis_products (F : MvPolynomial (Fin 3) R) (i : Fin 6) :
    quarticPetri F (integralSymmetricQuadraticBasis i)=
      Ideal.Quotient.mk (Ideal.span {F})
        ((X (linearLeft i):MvPolynomial (Fin 3) R)*X (linearRight i)) := by
  rw [actual_linear_products]
  rw [integralSymmetricQuadraticBasis,Module.Basis.map_apply]
  simp only [Pi.basisFun_apply]
  change quarticPetri F (symmetricQuadraticCoordinates (Pi.single i 1))=_
  rw [quartic_petri_actual_coordinates]
  congr 1
  classical
  simp [quadraticPolynomial,Pi.single_apply]

/-- In the computed product coordinates the integral multiplication matrix
is the unit matrix over every ring, including rings where 2 is not a unit. -/
theorem quartic_petri_coordinate_matrix_unit :
    IsUnit (integralPetriMatrix:Matrix (Fin 6) (Fin 6) R) := by
  rw [integral_petri_matrix]
  exact isUnit_one

end ArithCoh.Parshin.IterationEighteen
