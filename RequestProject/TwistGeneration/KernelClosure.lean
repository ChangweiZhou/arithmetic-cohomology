module

public import RequestProject.TwistGeneration.AffineKernelPresentations
public import RequestProject.TwistGeneration.AffineFiniteSections
public import RequestProject.TwistGeneration.RestrictionKernels
public import Mathlib.AlgebraicGeometry.Noetherian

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

instance {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (P : SheafOfModules.Presentation.{u} (M.restrict hU.fromSpec)) [P.IsFinite] :
    (presentationOverOfAffineRestriction M U hU P).IsFinite := by
  dsimp [presentationOverOfAffineRestriction]
  infer_instance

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

/-- Noetherianity makes the actual local kernel presentations finite. -/
def finiteKernelAffineOverPresentation {X : Scheme.{u}} [IsLocallyNoetherian X]
    {M N : X.Modules} [M.IsFinitePresentation] [N.IsQuasicoherent] (f : M ⟶ N)
    (U : X.Opens) (hU : IsAffineOpen U) :
    {P : SheafOfModules.Presentation.{u} ((kernel f).over U) // P.IsFinite} := by
  haveI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  haveI := restrict_isFinitePresentation M hU.fromSpec
  haveI := restrict_isQuasicoherent N hU.fromSpec
  haveI := finite_sections_of_isFinitePresentation (M.restrict hU.fromSpec)
  let P := finiteAffineKernelPresentation ((Scheme.Modules.restrictFunctor hU.fromSpec).map f)
  haveI : P.val.IsFinite := P.property
  exact ⟨presentationOverOfAffineRestriction (kernel f) U hU
    (SheafOfModules.Presentation.of_isIso.{u, u, u} (restrictKernelIso hU.fromSpec f).inv P.val),
    inferInstance⟩

/-- TP5: over a locally Noetherian scheme, the actual kernel of a morphism from a
finitely presented sheaf to a quasicoherent sheaf is finitely presented.
This applies in particular to every constructed finite-twist epimorphism. -/
theorem kernel_isFinitePresentation {X : Scheme.{u}} [IsLocallyNoetherian X]
    {M N : X.Modules} [M.IsFinitePresentation] [N.IsQuasicoherent] (f : M ⟶ N) :
    (kernel f).IsFinitePresentation := by
  let D : SheafOfModules.QuasicoherentData.{u, u, u, u} (kernel f) := {
    I := X.affineOpens
    X := fun U ↦ U.1
    coversTop := (TopologicalSpace.Opens.coversTop_iff _).mpr (iSup_affineOpens_eq_top X)
    presentation U := (finiteKernelAffineOverPresentation f U.1 U.2).val }
  haveI : D.IsFinitePresentation := {
    isFinite_presentation U := (finiteKernelAffineOverPresentation f U.1 U.2).property }
  constructor
  exact ⟨D, inferInstance⟩

end ArithCoh.TwistGeneration
