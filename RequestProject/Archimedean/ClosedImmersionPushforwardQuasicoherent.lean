module

public import RequestProject.Archimedean.OpenModulePushforwardComparison
public import RequestProject.Archimedean.AffineModulePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public section

/-! Actual closed-immersion direct image preserves quasicoherence. Every affine
target chart is compared with the pushforward by its actual section-ring map;
the proved affine counit then supplies the local presentations. -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory TopologicalSpace

local instance closedPushforwardWeakSheafify (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance closedPushforwardOverWeakSheafify (X : Scheme.{u}) (U : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over U) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance closedPushforwardOverLocallyBijective (X : Scheme.{u}) (U : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance

namespace ArithCoh.Archimedean
variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (M : X.Modules) (U : Y.Opens) (hU : IsAffineOpen U)

def originalAffineChartPushforwardIso :
    ((Scheme.Modules.pushforward i).obj M).restrict hU.fromSpec ≅
      (Scheme.Modules.pushforward (Spec.map (i.app U))).obj
        ((M.restrict (i ⁻¹ᵁ U).ι).restrict (hU.preimage i).isoSpec.inv) :=
  (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app
    ((Scheme.Modules.pushforward i).obj M) ≪≫
  (Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapIso
    (originalRestrictPushforwardIso i M U) ≪≫
  originalRestrictPushforwardIsoSquare (i ∣_ U) (Spec.map (i.app U))
    (hU.preimage i).isoSpec hU.isoSpec
    (Scheme.Opens.toSpecΓ_naturality i U).symm (M.restrict (i ⁻¹ᵁ U).ι)

variable [M.IsQuasicoherent]

def originalPushforwardAffinePresentation :
    SheafOfModules.Presentation.{u}
      (((Scheme.Modules.pushforward i).obj M).restrict hU.fromSpec) := by
  let N := (M.restrict (i ⁻¹ᵁ U).ι).restrict (hU.preimage i).isoSpec.inv
  haveI := originalRestriction_isQuasicoherent M (i ⁻¹ᵁ U).ι
  haveI := originalRestriction_isQuasicoherent
    (M.restrict (i ⁻¹ᵁ U).ι) (hU.preimage i).isoSpec.inv
  haveI : N.IsQuasicoherent := inferInstance
  haveI := affine_pushforward_isQuasicoherent (i.app U) N
  exact SheafOfModules.Presentation.of_isIso.{u, u, u}
    (originalAffineChartPushforwardIso i M U hU).inv
    (originalAffinePresentation ((Scheme.Modules.pushforward (Spec.map (i.app U))).obj N))

theorem originalClosedImmersion_pushforward_isQuasicoherent :
    ((Scheme.Modules.pushforward i).obj M).IsQuasicoherent := by
  let D : SheafOfModules.QuasicoherentData.{u, u, u, u}
      ((Scheme.Modules.pushforward i).obj M) := {
    I := Y.affineOpens
    X := fun U ↦ U.1
    coversTop := (Opens.coversTop_iff _).mpr (iSup_affineOpens_eq_top Y)
    presentation U := originalPresentationOverOfAffineRestriction
      ((Scheme.Modules.pushforward i).obj M) U.1 U.2
      (originalPushforwardAffinePresentation i M U.1 U.2) }
  exact D.isQuasicoherent

end ArithCoh.Archimedean
