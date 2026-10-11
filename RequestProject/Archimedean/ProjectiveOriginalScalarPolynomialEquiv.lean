import RequestProject.Archimedean.ProjectiveChartSectionKaehlerBasis
import RequestProject.Archimedean.ProjectiveCoordinatePolynomialEquiv

/-! The original coefficient ring, rather than its degree-zero copy, gives the
literal polynomial algebra of each actual projective chart. The equivalence
preserves the actual structural scalars and original coordinate sections. -/

noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

def projectiveOriginalScalarPolynomialRingEquiv (i : Fin (N + 1)) :
    MvPolynomial {j : Fin (N + 1) // j ≠ i} R ≃+*
      Γ(space R N, standardOpen R N i) :=
  (MvPolynomial.mapEquiv _
    (RingEquiv.ofBijective (constants R N) (constants_bijective R N))).trans
      ((projectiveCoordinatePolynomialEquiv R N i).toRingEquiv.trans
        (basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos).symm)

def projectiveOriginalScalarPolynomialAlgEquiv (i : Fin (N + 1)) :
    letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
    MvPolynomial {j : Fin (N + 1) // j ≠ i} R ≃ₐ[R]
      Γ(space R N, standardOpen R N i) := by
  letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
  refine { __ := projectiveOriginalScalarPolynomialRingEquiv R N i, commutes' := ?_ }
  intro r
  apply (basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos).injective
  change basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos
    ((basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos).symm
      (projectiveCoordinatePolynomialEquiv R N i
        (MvPolynomial.mapEquiv _
          (RingEquiv.ofBijective (constants R N) (constants_bijective R N))
            (MvPolynomial.C r)))) =
      basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos
        (standardChartScalar R N i r)
  rw [RingEquiv.apply_symm_apply, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
  exact ((projectiveCoordinatePolynomialEquiv R N i).commutes (constants R N r)).trans
    (basicSectionRingEquiv_standardChartScalar R N i r).symm

theorem projectiveOriginalScalarPolynomialAlgEquiv_X (i : Fin (N + 1))
    (j : {j : Fin (N + 1) // j ≠ i}) :
    letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
    projectiveOriginalScalarPolynomialAlgEquiv R N i (MvPolynomial.X j) =
      coordinateSection R N i j.val := by
  letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
  change (basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos).symm
    (projectiveCoordinatePolynomialEquiv R N i
      (MvPolynomial.mapEquiv _
        (RingEquiv.ofBijective (constants R N) (constants_bijective R N))
          (MvPolynomial.X j))) = _
  rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_X,
    projectiveCoordinatePolynomialEquiv_X]
  exact (projectiveChartSectionAlgEquiv_symm_coordinateFraction R N i j.val)

end ArithCoh.Projective
