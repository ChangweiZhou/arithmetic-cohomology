module

public import RequestProject.Archimedean.AffineQuasicoherentRestriction

@[expose] public section

/-! Actual presentations from the canonical affine counit, and their transport
back to the original open site. The second construction is the map used in
TwistGeneration/KernelClosure at pinned arithmetic-cohomology main 123b6877. -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory TopologicalSpace

local instance affinePresentationWeakSheafify (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance affinePresentationOverWeakSheafify (X : Scheme.{u}) (U : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over U) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

namespace ArithCoh.Archimedean

def originalAffinePresentation {R : CommRingCat.{u}} (M : (Spec R).Modules)
    [M.IsQuasicoherent] : SheafOfModules.Presentation.{u} M := by
  haveI : IsIso M.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  exact SheafOfModules.Presentation.of_isIso.{u, u, u} M.fromTildeΓ
    (presentationTilde _ Set.univ (by simp) _ (Submodule.span_eq _))

def originalPresentationOverOfAffineRestriction {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) (hU : IsAffineOpen U)
    (P : SheafOfModules.Presentation.{u} (M.restrict hU.fromSpec)) :
    SheafOfModules.Presentation.{u} (M.over U) := by
  let e : (M.restrict hU.fromSpec).restrict hU.isoSpec.hom ≅ M.restrict U.ι :=
    ((Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app M).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr (show hU.isoSpec.hom ≫ hU.fromSpec = U.ι by
        simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).app M
  exact Scheme.Modules.presentationOverOfRestrict M U
    (SheafOfModules.Presentation.of_isIso.{u, u, u} e.hom
      (Scheme.Modules.presentationRestrict hU.isoSpec.hom P))

end ArithCoh.Archimedean
