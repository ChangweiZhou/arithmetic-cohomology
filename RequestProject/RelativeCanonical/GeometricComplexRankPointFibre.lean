module

public import RequestProject.RelativeCanonical.GeometricComplexPointFibre
public import RequestProject.RelativeCanonical.RankFrameTransitionsCore
public import Mathlib.LinearAlgebra.Finsupp.Defs

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Finite-rank coordinates of the original geometric point fibre

SOURCE ONLY; not compiled or accepted. The carrier is the existing
GeometricComplexPointFibre F p, namely Gamma of the original point pullback.
A genuine restriction isomorphism induces its coordinates through the
canonical pullback-free comparison and the tilde/Gamma unit. The coordinate
change retains the original pulled sheaf-frame map.

The determinant identities below concern these actual fibre-coordinate
matrices. Their equality with evaluation of frameTransitionMatrix, and the
comparison with the determinant-cocycle line, are still separate obligations.
No pushforward base change, kernel preservation, or cohomology is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ArithCoh.RelativeCanonical

variable {X : Scheme.{0}} (F : X.Modules)
  (p : Spec (CommRingCat.of ℂ) ⟶ X) {n : ℕ}

/-- Pull the actual rank-n restriction frame along the actual point map.
The factorization is an explicit equality of the original scheme maps. -/
def pointPullbackRankFrameIso (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hp : pU ≫ U.ι = p)
    (e : F.restrict U.ι ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n)) :
    (Scheme.Modules.pullback p).obj F ≅
      SheafOfModules.free (R := (Spec (CommRingCat.of ℂ)).ringCatSheaf) (Fin n) :=
  (Scheme.Modules.pullbackCongr hp.symm).app F ≪≫
    (Scheme.Modules.pullbackComp pU U.ι).symm.app F ≪≫
    (Scheme.Modules.pullback pU).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app F ≪≫ e) ≪≫
    SheafOfModules.pullbackObjFreeIso pU.toRingCatSheafHom (Fin n)

/-- Canonical coordinates of the actual free sheaf on Spec C. The finite
function space is a coordinate target, never a replacement fibre carrier. -/
def geometricComplexFreeFibreIso (n : ℕ) :
    (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj
      (SheafOfModules.free (R := (Spec (CommRingCat.of ℂ)).ringCatSheaf) (Fin n)) ≅
        ModuleCat.of ℂ (Fin n → ℂ) :=
  (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (tildeFinsupp (R := CommRingCat.of ℂ) (Fin n)).symm ≪≫
    ((tilde.toTildeΓNatIso (R := CommRingCat.of ℂ)).app
      (ModuleCat.of ℂ (Fin n →₀ ℂ))).symm ≪≫
    (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin n)).toModuleIso

/-- The genuine point-pullback fibre in coordinates derived from its frame. -/
def geometricComplexRankPointFibreCoordinates (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hp : pU ≫ U.ι = p)
    (e : F.restrict U.ι ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n)) :
    GeometricComplexPointFibre F p ≃ₗ[ℂ] (Fin n → ℂ) :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (pointPullbackRankFrameIso F p U pU hp e) ≪≫
    geometricComplexFreeFibreIso n).toLinearEquiv

/-- On one common open, the actual point-frame change is the pullback of
precisely the original sheaf-frame change. No evaluated matrix is postulated. -/
theorem pointPullbackRankFrameIso_change (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (e₁ e₂ : F.restrict U.ι ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n)) :
    (pointPullbackRankFrameIso F p U pU hp e₂).inv ≫
        (pointPullbackRankFrameIso F p U pU hp e₁).hom =
      (SheafOfModules.pullbackObjFreeIso pU.toRingCatSheafHom (Fin n)).inv ≫
        (Scheme.Modules.pullback pU).map (e₂.inv ≫ e₁.hom) ≫
        (SheafOfModules.pullbackObjFreeIso pU.toRingCatSheafHom (Fin n)).hom := by
  have hcancel :
      (Scheme.Modules.pullback pU).map
          ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app F) ≫
        (Scheme.Modules.pullback pU).map
          ((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app F) = 𝟙 _ :=
    Iso.map_hom_inv_id ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F)
      (Scheme.Modules.pullback pU)
  simp [pointPullbackRankFrameIso, Functor.map_comp, Category.assoc, reassoc_of% hcancel]

section Transitions
variable {ι : Type} (U : ι → X.Opens)
  (pU : ∀ i, Spec (CommRingCat.of ℂ) ⟶ (U i).toScheme)
  (hp : ∀ i, pU i ≫ (U i).ι = p)
  (e : ∀ i, F.restrict (U i).ι ≅
    SheafOfModules.free (R := (U i).toScheme.ringCatSheaf) (Fin n))

/-- Coordinates j to coordinates i of the same original geometric fibre. -/
def geometricComplexRankPointFrameTransition (i j : ι) :
    (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  (geometricComplexRankPointFibreCoordinates F p (U j) (pU j) (hp j) (e j)).symm.trans
    (geometricComplexRankPointFibreCoordinates F p (U i) (pU i) (hp i) (e i))

theorem geometricComplexRankPointFrameTransition_apply (i j : ι)
    (v : GeometricComplexPointFibre F p) :
    geometricComplexRankPointFibreCoordinates F p (U i) (pU i) (hp i) (e i) v =
      geometricComplexRankPointFrameTransition F p U pU hp e i j
        (geometricComplexRankPointFibreCoordinates F p (U j) (pU j) (hp j) (e j) v) := by
  simp [geometricComplexRankPointFrameTransition]

/-- The matrix is computed from the actual point coordinates. -/
def geometricComplexRankPointFrameMatrix (i j : ι) : Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toMatrix'
    (geometricComplexRankPointFrameTransition F p U pU hp e i j).toLinearMap

@[simp] theorem geometricComplexRankPointFrameMatrix_apply (i j : ι) (a b : Fin n) :
    geometricComplexRankPointFrameMatrix F p U pU hp e i j a b =
      geometricComplexRankPointFibreCoordinates F p (U i) (pU i) (hp i) (e i)
        ((geometricComplexRankPointFibreCoordinates F p (U j) (pU j) (hp j) (e j)).symm
          (Pi.single b 1)) a :=
  LinearMap.toMatrix'_apply _ _ _

theorem geometricComplexRankPointFrameMatrix_id (i : ι) :
    geometricComplexRankPointFrameMatrix F p U pU hp e i i = 1 := by
  have h : (geometricComplexRankPointFrameTransition F p U pU hp e i i).toLinearMap =
      LinearMap.id := by
    ext v j
    simp [geometricComplexRankPointFrameTransition]
  rw [geometricComplexRankPointFrameMatrix, h, LinearMap.toMatrix'_id]

theorem geometricComplexRankPointFrameMatrix_comp (i j k : ι) :
    geometricComplexRankPointFrameMatrix F p U pU hp e i j *
        geometricComplexRankPointFrameMatrix F p U pU hp e j k =
      geometricComplexRankPointFrameMatrix F p U pU hp e i k := by
  rw [geometricComplexRankPointFrameMatrix, geometricComplexRankPointFrameMatrix,
    ← LinearMap.toMatrix'_comp]
  congr 1
  ext v a
  simp [geometricComplexRankPointFrameTransition]

/-- Determinant and reversed determinant of the actual fibre-coordinate
change are inverse, including n=0. This is not yet a sheaf determinant comparison. -/
theorem geometricComplexRankPointFrameMatrix_det_inverse (i j : ι) :
    (geometricComplexRankPointFrameMatrix F p U pU hp e i j).det *
      (geometricComplexRankPointFrameMatrix F p U pU hp e j i).det = 1 := by
  rw [← Matrix.det_mul, geometricComplexRankPointFrameMatrix_comp,
    geometricComplexRankPointFrameMatrix_id, Matrix.det_one]

theorem geometricComplexRankPointFrameMatrix_det_ne_zero (i j : ι) :
    (geometricComplexRankPointFrameMatrix F p U pU hp e i j).det ≠ 0 := by
  intro h
  have hprod := geometricComplexRankPointFrameMatrix_det_inverse F p U pU hp e i j
  rw [h, zero_mul] at hprod
  exact zero_ne_one hprod

end Transitions

/-- The empty-rank determinant is one; no positive-rank assumption is used. -/
theorem geometricComplexRankPointFrameMatrix_rank_zero {ι : Type}
    (U : ι → X.Opens)
    (pU : ∀ i, Spec (CommRingCat.of ℂ) ⟶ (U i).toScheme)
    (hp : ∀ i, pU i ≫ (U i).ι = p)
    (e : ∀ i, F.restrict (U i).ι ≅
      SheafOfModules.free (R := (U i).toScheme.ringCatSheaf) (Fin 0)) (i j : ι) :
    (geometricComplexRankPointFrameMatrix F p U pU hp e i j).det = 1 :=
  Matrix.det_fin_zero

end ArithCoh.RelativeCanonical
