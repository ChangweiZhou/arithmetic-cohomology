module

public import RequestProject.TwistGeneration.AffineKernelPresentationCore
public import RequestProject.TwistGeneration.AffineDenominators
public import RequestProject.TwistGeneration.RestrictionKernelsCore

/-! Actual kernels of coherent module sheaves, proved from their affine module kernels. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

local instance {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) :
    HasSheafify J AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := J) (D := AddCommGrpCat.{u})
local instance {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) :
    HasWeakSheafify J AddCommGrpCat.{u} := HasSheafify.isRightAdjoint
local instance {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) :
    J.WEqualsLocallyBijective AddCommGrpCat.{u} := inferInstance
local instance {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) :
    J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u}) := inferInstance

namespace ArithCoh.TwistGeneration

/-- Transport a genuine presentation from the canonical affine Spec chart to the over-open site. -/
def presentationOverOfAffineRestriction {X : Scheme.{u}} (M : X.Modules)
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

/-- Every affine open sees the actual kernel as a genuinely presented module sheaf. -/
def kernelAffineOverPresentation {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N)
    (U : X.Opens) (hU : IsAffineOpen U) :
    SheafOfModules.Presentation.{u} ((kernel f).over U) := by
  haveI := restrict_isQuasicoherent M hU.fromSpec
  haveI := restrict_isQuasicoherent N hU.fromSpec
  exact presentationOverOfAffineRestriction (kernel f) U hU
    (SheafOfModules.Presentation.of_isIso.{u, u, u} (restrictKernelIso hU.fromSpec f).inv
      (affineKernelPresentation ((Scheme.Modules.restrictFunctor hU.fromSpec).map f)))

/-- Quasicoherence of actual kernels, obtained by the affine-local module kernel comparison. -/
theorem kernel_isQuasicoherent {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) :
    (kernel f).IsQuasicoherent := by
  let D : SheafOfModules.QuasicoherentData.{u, u, u, u} (kernel f) := {
    I := X.affineOpens
    X := fun U ↦ U.1
    coversTop := (TopologicalSpace.Opens.coversTop_iff _).mpr (iSup_affineOpens_eq_top X)
    presentation U := kernelAffineOverPresentation f U.1 U.2 }
  exact D.isQuasicoherent


end ArithCoh.TwistGeneration
