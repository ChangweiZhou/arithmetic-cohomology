module

public import RequestProject.ClosedImmersion.AffineBaseChange
public import RequestProject.RelativeCanonical.ConormalSheaf
public import RequestProject.TwistGeneration.KernelQuasicoherentCore

/-! Actual closed-immersion pushforward preserves quasicoherence through its native
canonical affine-chart comparison. -/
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

namespace ArithCoh.ClosedImmersion

/-- The original direct image has an actual presentation on every affine open. -/
def closedImmersionPushforwardAffineOverPresentation
    {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (M : X.Modules) [M.IsQuasicoherent] (U : Y.Opens) (hU : IsAffineOpen U) :
    SheafOfModules.Presentation.{u} (((Scheme.Modules.pushforward i).obj M).over U) := by
  let N := (M.restrict (i ⁻¹ᵁ U).ι).restrict (hU.preimage i).isoSpec.inv
  haveI := ArithCoh.TwistGeneration.restrict_isQuasicoherent M (i ⁻¹ᵁ U).ι
  haveI : N.IsQuasicoherent :=
    ArithCoh.TwistGeneration.restrict_isQuasicoherent
      (M.restrict (i ⁻¹ᵁ U).ι) (hU.preimage i).isoSpec.inv
  let F := (Scheme.Modules.pushforward (Spec.map (i.app U))).obj N
  haveI : F.IsQuasicoherent := affine_pushforward_isQuasicoherent (i.app U) N
  let P : SheafOfModules.Presentation.{u} F :=
    SheafOfModules.Presentation.of_isIso.{u, u, u} (asIso F.fromTildeΓ).hom
      (presentationTilde _ Set.univ (by simp) _ (Submodule.span_eq _))
  exact ArithCoh.TwistGeneration.presentationOverOfAffineRestriction
    ((Scheme.Modules.pushforward i).obj M) U hU
      (SheafOfModules.Presentation.of_isIso.{u, u, u}
        (affineChartPushforwardIso i M U hU).inv P)

/-- Quasicoherence of the actual pushforward, derived from the actual source sheaf. -/
theorem closedImmersion_pushforward_isQuasicoherent_of_isQuasicoherent
    {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (M : X.Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward i).obj M).IsQuasicoherent := by
  let D : SheafOfModules.QuasicoherentData.{u, u, u, u}
      ((Scheme.Modules.pushforward i).obj M) := {
    I := Y.affineOpens
    X := fun U ↦ U.1
    coversTop := (TopologicalSpace.Opens.coversTop_iff _).mpr (iSup_affineOpens_eq_top Y)
    presentation U := closedImmersionPushforwardAffineOverPresentation i M U.1 U.2 }
  exact D.isQuasicoherent

end ArithCoh.ClosedImmersion

namespace ArithCoh.RelativeCanonical

/-- The genuine embedding ideal is quasicoherent: both unit modules and the actual
closed-immersion pushforward have their quasicoherence derived here. -/
theorem immersionIdealSheaf_isQuasicoherent_of_isClosedImmersion
    {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] :
    (immersionIdealSheaf i).IsQuasicoherent := by
  haveI : (SheafOfModules.unit Y.ringCatSheaf).IsQuasicoherent :=
    SheafOfModules.Presentation.isQuasicoherent SheafOfModules.presentationUnit
  haveI : (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent :=
    SheafOfModules.Presentation.isQuasicoherent SheafOfModules.presentationUnit
  haveI := ArithCoh.ClosedImmersion.closedImmersion_pushforward_isQuasicoherent_of_isQuasicoherent
    i (SheafOfModules.unit X.ringCatSheaf)
  exact ArithCoh.TwistGeneration.kernel_isQuasicoherent (structureSheafMap i)

end ArithCoh.RelativeCanonical
