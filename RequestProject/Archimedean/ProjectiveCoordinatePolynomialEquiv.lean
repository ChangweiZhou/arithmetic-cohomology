module

public import RequestProject.Archimedean.ProjectiveCoordinateComplementGeneration
public import RequestProject.Archimedean.ProjectiveDehomogenization

/-! The actual degree-zero localization is a polynomial ring in exactly the
non-denominator coordinates, over the actual degree-zero coefficient ring. -/

@[expose] public noncomputable section

open MvPolynomial HomogeneousLocalization

namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

 def projectiveCoordinatePolynomialMap (i : Fin (N + 1)) :
    DehomogeneousPolynomial R N i →ₐ[grading R N 0] Away (grading R N) (X i) :=
  aeval (fun j : {j : Fin (N + 1) // j ≠ i} => coordinateFraction R N i j.val)

 theorem projectiveCoordinatePolynomialMap_surjective (i : Fin (N + 1)) :
    Function.Surjective (projectiveCoordinatePolynomialMap R N i) := by
  rw [← AlgHom.range_eq_top]
  change (MvPolynomial.aeval
    (fun j : {j : Fin (N + 1) // j ≠ i} => coordinateFraction R N i j.val)).range = ⊤
  rw [← Algebra.adjoin_range_eq_range_aeval]
  exact coordinateFractions_complement_adjoin_top R N i

 theorem projectiveDehomogenize_leftInverse (i : Fin (N + 1)) :
    Function.LeftInverse (projectiveDehomogenize R N i)
      (projectiveCoordinatePolynomialMap R N i) := by
  have h : (projectiveDehomogenize R N i).comp
      (projectiveCoordinatePolynomialMap R N i).toRingHom =
      RingHom.id (DehomogeneousPolynomial R N i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [projectiveCoordinatePolynomialMap]
    · intro j
      simp [projectiveCoordinatePolynomialMap]
  intro p
  exact RingHom.congr_fun h p

/-- No chart-ring equivalence is assumed: generation supplies surjectivity,
while actual dehomogenization supplies the left inverse. -/
 def projectiveCoordinatePolynomialEquiv (i : Fin (N + 1)) :
    DehomogeneousPolynomial R N i ≃ₐ[grading R N 0] Away (grading R N) (X i) :=
  AlgEquiv.ofBijective (projectiveCoordinatePolynomialMap R N i)
    ⟨(projectiveDehomogenize_leftInverse R N i).injective,
      projectiveCoordinatePolynomialMap_surjective R N i⟩

@[simp] theorem projectiveCoordinatePolynomialEquiv_X (i : Fin (N + 1))
    (j : {j : Fin (N + 1) // j ≠ i}) :
    projectiveCoordinatePolynomialEquiv R N i (X j) = coordinateFraction R N i j.val :=
  MvPolynomial.aeval_X _ _

 theorem projectiveCoordinatePolynomialEquiv_symm (i : Fin (N + 1))
    (a : Away (grading R N) (X i)) :
    (projectiveCoordinatePolynomialEquiv R N i).symm a = projectiveDehomogenize R N i a := by
  obtain ⟨p, rfl⟩ := (projectiveCoordinatePolynomialEquiv R N i).surjective a
  exact ((projectiveCoordinatePolynomialEquiv R N i).symm_apply_apply p).trans
    (projectiveDehomogenize_leftInverse R N i p).symm

end ArithCoh.Projective
