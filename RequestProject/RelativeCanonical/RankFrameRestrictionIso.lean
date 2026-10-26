module

public import RequestProject.RelativeCanonical.ModuleRankFramesCore

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Recovering the actual finite-free sheaf frame from natural coordinates

Source candidate for the original ordered quotient's point-fibre comparison.
The input is the existing ModuleRankFrameOn, including its restriction law
on every subopen. Its same coordinates construct a sheaf isomorphism with
the actual finite free sheaf. No fibre or base-change comparison is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ArithCoh.RelativeCanonical

section FreeCoordinates
variable {D : Type} [Category.{0} D] {J : GrothendieckTopology D}
  (R : Sheaf J RingCat.{0})
  [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  [J.HasSheafCompose (forget₂ RingCat.{0} AddCommGrpCat.{0})]

theorem freeSheafEvaluationIso_apply_projection (n : ℕ) (W : Dᵒᵖ)
    (s : (SheafOfModules.evaluation R W).obj
      (SheafOfModules.free (R := R) (Fin n))) (j : Fin n) :
    (freeSheafEvaluationIso R n W).hom s j =
      (freeSheafProjection R n j).val.app W s :=
  ConcreteCategory.congr_hom (freeSheafEvaluationIso_projection R n W j) s

/-- The finite-free coordinates commute with actual restrictions because
they are the categorical coordinate projections of that same free sheaf. -/
theorem freeSheafEvaluationIso_restrict (n : ℕ) {W V : Dᵒᵖ} (f : W ⟶ V)
    (s : (SheafOfModules.evaluation R W).obj
      (SheafOfModules.free (R := R) (Fin n))) (j : Fin n) :
    (freeSheafEvaluationIso R n V).hom
        ((SheafOfModules.free (R := R) (Fin n)).val.map f s) j =
      R.val.map f ((freeSheafEvaluationIso R n W).hom s j) := by
  rw [freeSheafEvaluationIso_apply_projection, freeSheafEvaluationIso_apply_projection]
  exact PresheafOfModules.naturality_apply (freeSheafProjection R n j).val f s

end FreeCoordinates

variable {X : Scheme.{0}} {F : X.Modules} {U : X.Opens} {n : ℕ}

local instance rankFrameOverWeakSheafify (V : X.Opens) :
    HasWeakSheafify ((Opens.grothendieckTopology X).over V) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint

local instance rankFrameOverLocallyBijective (V : X.Opens) :
    ((Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{0} :=
  inferInstance

/-- Assemble the supplied natural coordinates into the actual over-site
finite-free sheaf isomorphism. The inverse is assembled from the same
coordinate equivalences, rather than separately chosen on each open. -/
def rankFrameOverIso (A : ModuleRankFrameOn F U n) :
    F.over U ≅ SheafOfModules.free (R := X.ringCatSheaf.over U) (Fin n) := by
  let R := X.ringCatSheaf.over U
  let e := fun W : (Over U)ᵒᵖ =>
    (A.e W.unop.left W.unop.hom.le).toModuleIso ≪≫
      (freeSheafEvaluationIso R n W).symm
  have he (W : (Over U)ᵒᵖ) (s : (F.over U).val.obj W) :
      (freeSheafEvaluationIso R n W).hom ((e W).hom s) =
        A.e W.unop.left W.unop.hom.le s := by
    exact (freeSheafEvaluationIso R n W).inv_hom_id_apply _
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk e ?_)
  intro W V f
  ext s
  apply (freeSheafEvaluationIso R n V).toLinearEquiv.injective
  ext j
  change (freeSheafEvaluationIso R n V).hom
      ((e V).hom ((F.over U).val.map f s)) j =
    (freeSheafEvaluationIso R n V).hom
      ((SheafOfModules.free (R := R) (Fin n)).val.map f ((e W).hom s)) j
  rw [he, freeSheafEvaluationIso_restrict, he]
  exact A.res W.unop.left V.unop.left W.unop.hom.le f.unop.left.le s j

/-- The actual open-scheme restriction is finite free. This is the reverse
direction of moduleRankFrameOfRestrictionIso, with no new premise. -/
def rankFrameRestrictionIso (A : ModuleRankFrameOn F U n) :
    F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n) := by
  let E := Scheme.Modules.overEquiv U
  exact ((Scheme.Modules.overFunctorEquiv U).app F).symm ≪≫
    E.functor.mapIso (rankFrameOverIso A) ≪≫
    (asIso (sigmaComparison E.functor (fun _ : Fin n =>
      SheafOfModules.unit (X.ringCatSheaf.over U)))).symm ≪≫
    Sigma.mapIso (fun _ : Fin n => U.sheafOfModulesEquivOverUnit X.ringCatSheaf)

end ArithCoh.RelativeCanonical
