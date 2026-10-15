module

public import RequestProject.RelativeCanonical.FreeSheafSections
public import RequestProject.ClosedImmersion.OpenRestriction
public import RequestProject.RelativeCanonical.ModuleLineCoordinatesCore

/-! Original sectionwise coordinates of a genuine finite-free restriction.
Exact original bodies, separated from cohomology compatibility imports. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} {F : X.Modules} {U : X.Opens}

local instance (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (V : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{0} :=
  inferInstance

structure ModuleRankFrameOn (F : X.Modules) (U : X.Opens) (n : ℕ) where
  e : ∀ W : X.Opens, W ≤ U → Γ(F, W) ≃ₗ[Γ(X, W)] (Fin n → Γ(X, W))
  res : ∀ (W W' : X.Opens) (hW : W ≤ U) (h : W' ≤ W) (s : Γ(F, W)) (j : Fin n),
    e W' (h.trans hW) (F.presheaf.map (homOfLE h).op s) j =
      ArithCoh.Geom.resO h (e W hW s j)

/-- An actual restriction frame transports to the over-open module site. -/
def overFreeIsoOfRestrictIso {n : ℕ}
    (t : F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n)) :
    F.over U ≅ SheafOfModules.free (R := X.ringCatSheaf.over U) (Fin n) := by
  let E := Scheme.Modules.overEquiv U
  exact E.unitIso.app (F.over U) ≪≫
    E.inverse.mapIso ((Scheme.Modules.overFunctorEquiv U).app F ≪≫ t) ≪≫
    (asIso (sigmaComparison E.inverse (fun _ : Fin n =>
      SheafOfModules.unit U.toScheme.ringCatSheaf))).symm ≪≫
    Sigma.mapIso (fun _ : Fin n => U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf)

/-- Coordinates furnished by an actual over-open finite-free frame. -/
def overFrameCoordinates {n : ℕ}
    (t : F.over U ≅ SheafOfModules.free (R := X.ringCatSheaf.over U) (Fin n))
    (W : X.Opens) (hW : W ≤ U) : Γ(F, W) ≃ₗ[Γ(X, W)] (Fin n → Γ(X, W)) :=
  (((SheafOfModules.evaluation (X.ringCatSheaf.over U) (op (Over.mk (homOfLE hW)))).mapIso t) ≪≫
    freeSheafEvaluationIso (X.ringCatSheaf.over U) n (op (Over.mk (homOfLE hW)))).toLinearEquiv

lemma overFrameCoordinates_apply {n : ℕ}
    (t : F.over U ≅ SheafOfModules.free (R := X.ringCatSheaf.over U) (Fin n))
    (W : X.Opens) (hW : W ≤ U) (s : Γ(F, W)) (j : Fin n) :
    overFrameCoordinates t W hW s j =
      (t.hom ≫ freeSheafProjection (X.ringCatSheaf.over U) n j).val.app
        (op (Over.mk (homOfLE hW))) s := by
  exact ConcreteCategory.congr_hom
    (freeSheafEvaluationIso_projection (X.ringCatSheaf.over U) n
      (op (Over.mk (homOfLE hW))) j) (t.hom.val.app _ s)

/-- The derived coordinates commute with actual restrictions. -/
def moduleRankFrameOfOverIso {n : ℕ}
    (t : F.over U ≅ SheafOfModules.free (R := X.ringCatSheaf.over U) (Fin n)) :
    ModuleRankFrameOn F U n where
  e := overFrameCoordinates t
  res W W' hW h s j := by
    rw [overFrameCoordinates_apply, overFrameCoordinates_apply]
    let g : Over.mk (homOfLE (h.trans hW)) ⟶ Over.mk (homOfLE hW) :=
      Over.homMk (homOfLE h) (by cat_disch)
    exact PresheafOfModules.naturality_apply
      (t.hom ≫ freeSheafProjection (X.ringCatSheaf.over U) n j).val g.op s

/-- Genuine sheaf isomorphisms give natural finite-rank coordinates, not assumed ones. -/
def moduleRankFrameOfRestrictionIso {n : ℕ}
    (t : F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n)) :
    ModuleRankFrameOn F U n :=
  moduleRankFrameOfOverIso (overFreeIsoOfRestrictIso t)

end ArithCoh.RelativeCanonical
