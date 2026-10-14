module

public import RequestProject.Mumford.PositiveNormCoordinateCore

/-! Exact original positive-norm full coordinate/conjugacy declarations. -/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

section PrincipalPositiveCoordinates

variable {R K X Y Z : Type*}
  [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]
  [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

/-- **FULL map-level positive norm conjugacy on original principal
determinant ideals.** Given the actual geometric generator identity,
the map on every element is forced; the proof does not assume any
norm-line square, and retains all three reference scalars.

In the original Cartier application δB/δP/δT will be computed
from the ACTUAL S6 bases, not externally provided units. -/
theorem positiveMap_principalConjugacy
    (eT : X ≃ₗ[R] R) (eP : Y ≃ₗ[R] R) (eB : Z ≃ₗ[R] R)
    (δT δP δB : K)
    (hT : δT ≠ 0) (hP : δP ≠ 0) (hB : δB ≠ 0)
    (s : (X ⊗[R] Module.Dual R Y) ≃ₗ[R]
      (Y ⊗[R] Module.Dual R Z))
    (hgen : s (positiveFrameTensor eT eP) =
      positiveFrameTensor eP eB) :
    ((positiveFrameToPrincipalSource eT eP δT δP hT hP).symm.trans s).trans
      (positiveFrameToPrincipalTarget eP eB δP δB hP hB) =
        principalPositiveNormMap (R := R) δT δP δB hT hP hB := by
  have hCoord := positiveMap_coordinateConjugacy eT eP eB s hgen
  have hUnit (x : R ⊗[R] Module.Dual R R) :
      positiveTargetCoordinates eP eB
        (s ((positiveSourceCoordinates eT eP).symm x)) = x := by
    exact LinearEquiv.congr_fun hCoord x
  apply LinearEquiv.ext
  intro z
  simp only [positiveFrameToPrincipalSource,
    positiveFrameToPrincipalTarget, principalPositiveNormMap,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
  rw [hUnit]
  simp only [LinearEquiv.symm_symm]

end PrincipalPositiveCoordinates

end ArithCoh.Mumford.FiniteNormSquare
