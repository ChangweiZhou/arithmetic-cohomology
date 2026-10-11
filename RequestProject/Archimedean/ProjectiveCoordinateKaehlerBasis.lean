module

public import RequestProject.Archimedean.ProjectiveCoordinatePolynomialEquiv
public import Mathlib.RingTheory.Kaehler.Polynomial
public import RequestProject.Archimedean.KaehlerBasisAlgEquiv

/-! The literal universal coordinate differentials form a basis of the
actual standard projective chart localization. -/

@[expose] public noncomputable section

open MvPolynomial HomogeneousLocalization

namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

 theorem projectiveCoordinateFraction_exists_kaehlerBasis (i : Fin (N + 1)) :
    ∃ b : Module.Basis {j : Fin (N + 1) // j ≠ i} (Away (grading R N) (X i))
        (KaehlerDifferential (grading R N 0) (Away (grading R N) (X i))),
      ∀ j, b j = KaehlerDifferential.D (grading R N 0) (Away (grading R N) (X i))
        (coordinateFraction R N i j.val) := by
  obtain ⟨b, hb⟩ := ArithCoh.Archimedean.exists_kaehlerBasis_of_algEquiv
    (projectiveCoordinatePolynomialEquiv R N i)
    (fun j : {j : Fin (N + 1) // j ≠ i} => (X j : DehomogeneousPolynomial R N i))
    (KaehlerDifferential.mvPolynomialBasis (grading R N 0)
      {j : Fin (N + 1) // j ≠ i})
    (fun j => KaehlerDifferential.mvPolynomialBasis_apply _ _ j)
  refine ⟨b, ?_⟩
  intro j
  rw [hb, projectiveCoordinatePolynomialEquiv_X]

end ArithCoh.Projective
