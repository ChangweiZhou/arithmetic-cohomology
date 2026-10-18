module

public import RequestProject.Mumford.FiniteNormPrincipalCoordinatesCore
public import RequestProject.Mumford.FrameToFixedIdeal

/-! Factor and transport the exact positive source/target definitions through
fixed determinant ideals. All dual factors have the original inverse variance. -/

@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Mumford.FiniteNormSquare

variable {R K X X' Y Y' : Type*}
  [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X']
  [AddCommGroup Y] [Module R Y] [AddCommGroup Y'] [Module R Y']

/-- The exact original source transport factors into the two independently
constructed component maps, with the second map inverse-dualized. -/
theorem positiveFrameToFixedSource_factor
    (I J : Submodule R K) (eX : X ≃ₗ[R] R) (eY : Y ≃ₗ[R] R)
    (δX δY : K) (hX : δX ≠ 0) (hY : δY ≠ 0)
    (hI : I = Submodule.span R {δX}) (hJ : J = Submodule.span R {δY}) :
    (positiveFrameToPrincipalSource eX eY δX δY hX hY).trans
      (TensorProduct.congr
        (LinearEquiv.ofEq I (Submodule.span R {δX}) hI)
        (LinearEquiv.ofEq J (Submodule.span R {δY}) hJ).symm.dualMap).symm =
      TensorProduct.congr (frameToFixedIdeal I eX δX hX hI)
        (frameToFixedIdeal J eY δY hY hJ).symm.dualMap := by
  apply LinearEquiv.toLinearMap_injective
  exact TensorProduct.ext' (fun x φ => rfl)

/-- The exact original target transport has the identical inverse-dual
factorization, now for its positive and finite-algebra determinant factors. -/
theorem positiveFrameToFixedTarget_factor
    (I J : Submodule R K) (eX : X ≃ₗ[R] R) (eY : Y ≃ₗ[R] R)
    (δX δY : K) (hX : δX ≠ 0) (hY : δY ≠ 0)
    (hI : I = Submodule.span R {δX}) (hJ : J = Submodule.span R {δY}) :
    (positiveFrameToPrincipalTarget eX eY δX δY hX hY).trans
      (TensorProduct.congr
        (LinearEquiv.ofEq I (Submodule.span R {δX}) hI)
        (LinearEquiv.ofEq J (Submodule.span R {δY}) hJ).symm.dualMap).symm =
      TensorProduct.congr (frameToFixedIdeal I eX δX hX hI)
        (frameToFixedIdeal J eY δY hY hJ).symm.dualMap := by
  exact positiveFrameToFixedSource_factor I J eX eY δX δY hX hY hI hJ

/-- Full original-shaped source square from the two genuine reference
transitions; no source/target transport square is assumed. -/
theorem positiveFrameToFixedSource_naturality
    (I J : Submodule R K)
    (eX : X ≃ₗ[R] R) (eX' : X' ≃ₗ[R] R)
    (eY : Y ≃ₗ[R] R) (eY' : Y' ≃ₗ[R] R)
    (uX : X ≃ₗ[R] X') (uY : Y ≃ₗ[R] Y')
    (δX δX' δY δY' : K)
    (hX : δX ≠ 0) (hX' : δX' ≠ 0) (hY : δY ≠ 0) (hY' : δY' ≠ 0)
    (hI : I = Submodule.span R {δX}) (hI' : I = Submodule.span R {δX'})
    (hJ : J = Submodule.span R {δY}) (hJ' : J = Submodule.span R {δY'})
    (hx : δX = frameTransitionScalar eX eX' uX • δX')
    (hy : δY = frameTransitionScalar eY eY' uY • δY') :
    (positiveFrameToPrincipalSource eX eY δX δY hX hY).trans
      (TensorProduct.congr
        (LinearEquiv.ofEq I (Submodule.span R {δX}) hI)
        (LinearEquiv.ofEq J (Submodule.span R {δY}) hJ).symm.dualMap).symm =
      (TensorProduct.congr uX uY.symm.dualMap).trans
        ((positiveFrameToPrincipalSource eX' eY' δX' δY' hX' hY').trans
          (TensorProduct.congr
            (LinearEquiv.ofEq I (Submodule.span R {δX'}) hI')
            (LinearEquiv.ofEq J (Submodule.span R {δY'}) hJ').symm.dualMap).symm) := by
  rw [positiveFrameToFixedSource_factor, positiveFrameToFixedSource_factor]
  rw [frameToFixedIdeal_naturality I eX eX' uX δX δX' hX hX' hI hI' hx,
    frameToFixedIdeal_naturality J eY eY' uY δY δY' hY hY' hJ hJ' hy,
    LinearEquiv.trans_symm, ← LinearEquiv.dualMap_trans, TensorProduct.congr_trans]

/-- The target square uses exactly the same construction on the other pair
of determinant factors; the inverse-dual orientation is retained. -/
theorem positiveFrameToFixedTarget_naturality
    (I J : Submodule R K)
    (eX : X ≃ₗ[R] R) (eX' : X' ≃ₗ[R] R)
    (eY : Y ≃ₗ[R] R) (eY' : Y' ≃ₗ[R] R)
    (uX : X ≃ₗ[R] X') (uY : Y ≃ₗ[R] Y')
    (δX δX' δY δY' : K)
    (hX : δX ≠ 0) (hX' : δX' ≠ 0) (hY : δY ≠ 0) (hY' : δY' ≠ 0)
    (hI : I = Submodule.span R {δX}) (hI' : I = Submodule.span R {δX'})
    (hJ : J = Submodule.span R {δY}) (hJ' : J = Submodule.span R {δY'})
    (hx : δX = frameTransitionScalar eX eX' uX • δX')
    (hy : δY = frameTransitionScalar eY eY' uY • δY') :
    (positiveFrameToPrincipalTarget eX eY δX δY hX hY).trans
      (TensorProduct.congr
        (LinearEquiv.ofEq I (Submodule.span R {δX}) hI)
        (LinearEquiv.ofEq J (Submodule.span R {δY}) hJ).symm.dualMap).symm =
      (TensorProduct.congr uX uY.symm.dualMap).trans
        ((positiveFrameToPrincipalTarget eX' eY' δX' δY' hX' hY').trans
          (TensorProduct.congr
            (LinearEquiv.ofEq I (Submodule.span R {δX'}) hI')
            (LinearEquiv.ofEq J (Submodule.span R {δY'}) hJ').symm.dualMap).symm) := by
  exact positiveFrameToFixedSource_naturality I J eX eX' eY eY' uX uY
    δX δX' δY δY' hX hX' hY hY' hI hI' hJ hJ' hx hy

end ArithCoh.Mumford.FiniteNormSquare
