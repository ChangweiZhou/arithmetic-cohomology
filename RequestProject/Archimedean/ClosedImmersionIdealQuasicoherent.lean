import RequestProject.Archimedean.ClosedImmersionPushforwardQuasicoherent
import RequestProject.Archimedean.OpenModuleKernelComparison
import RequestProject.Archimedean.ActualAffineConormalSheaf
import RequestProject.TwistGeneration.AffineKernels

/-! Quasicoherence of the actual closed-immersion ideal is derived from the
genuine affine kernel presentations and actual direct image. The resulting
global conormal comparison has no extra quasicoherence hypothesis. -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.RelativeCanonical

local instance closedIdealWeakSheafify (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance closedIdealOverWeakSheafify (X : Scheme.{u}) (U : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over U) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance closedIdealOverLocallyBijective (X : Scheme.{u}) (U : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance

namespace ArithCoh.Archimedean

def originalKernelAffinePresentation {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N)
    (U : X.Opens) (hU : IsAffineOpen U) :
    SheafOfModules.Presentation.{u} ((kernel f).over U) := by
  haveI := originalRestriction_isQuasicoherent M hU.fromSpec
  haveI := originalRestriction_isQuasicoherent N hU.fromSpec
  haveI := ArithCoh.TwistGeneration.affine_kernel_isQuasicoherent
    ((Scheme.Modules.restrictFunctor hU.fromSpec).map f)
  exact originalPresentationOverOfAffineRestriction (kernel f) U hU
    (SheafOfModules.Presentation.of_isIso.{u, u, u}
      (originalRestrictKernelIso hU.fromSpec f).inv
      (originalAffinePresentation (kernel ((Scheme.Modules.restrictFunctor hU.fromSpec).map f))))

theorem originalKernel_isQuasicoherent {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) :
    (kernel f).IsQuasicoherent := by
  let D : SheafOfModules.QuasicoherentData.{u, u, u, u} (kernel f) := {
    I := X.affineOpens
    X := fun U ↦ U.1
    coversTop := (Opens.coversTop_iff _).mpr (iSup_affineOpens_eq_top X)
    presentation U := originalKernelAffinePresentation f U.1 U.2 }
  exact D.isQuasicoherent

theorem originalClosedImmersionIdeal_isQuasicoherent {X Y : Scheme.{u}}
    (i : X ⟶ Y) [IsClosedImmersion i] :
    (immersionIdealSheaf i).IsQuasicoherent := by
  haveI : (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent :=
    SheafOfModules.Presentation.isQuasicoherent.{u, u, u}
      (SheafOfModules.presentationUnit.{u} (R := X.ringCatSheaf))
  haveI : (SheafOfModules.unit Y.ringCatSheaf).IsQuasicoherent :=
    SheafOfModules.Presentation.isQuasicoherent.{u, u, u}
      (SheafOfModules.presentationUnit.{u} (R := Y.ringCatSheaf))
  haveI := originalClosedImmersion_pushforward_isQuasicoherent i
    (SheafOfModules.unit X.ringCatSheaf)
  exact originalKernel_isQuasicoherent (structureSheafMap i)

def originalClosedConormalAffineTensorIso {X Y : Scheme.{u}} (i : X ⟶ Y)
    [IsClosedImmersion i] (U : Y.Opens) (hU : IsAffineOpen U) :
    (immersionConormalSheaf i).restrict (hU.preimage i).fromSpec ≅
      tilde ((ModuleCat.extendScalars (i.app U).hom).obj
        (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))) := by
  haveI := originalClosedImmersionIdeal_isQuasicoherent i
  exact originalConormalAffineTensorIso i U hU

end ArithCoh.Archimedean
