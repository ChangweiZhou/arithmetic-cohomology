module
public import RequestProject.RelativeCanonical.IdealSections
public import RequestProject.ClosedImmersion.SectionModuleComparison
public import RequestProject.TwistGeneration.AffineDenominators

/-! The actual global ideal sheaf has the actual embedding kernel as its affine
tilde model. Quasicoherence is an explicit helper premise, discharged separately
for the arithmetic-surface embedding. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)
  [(immersionIdealSheaf i).IsQuasicoherent]

/-- Canonical affine tilde comparison for the actual global kernel ideal sheaf. -/
def idealAffineTildeIso (U : Y.Opens) (hU : IsAffineOpen U) :
    (immersionIdealSheaf i).restrict hU.fromSpec ≅
      tilde (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)) := by
  let M := immersionIdealSheaf i
  let F := (M.restrict U.ι).restrict hU.isoSpec.inv
  haveI := ArithCoh.TwistGeneration.restrict_isQuasicoherent M U.ι
  haveI := ArithCoh.TwistGeneration.restrict_isQuasicoherent (M.restrict U.ι) hU.isoSpec.inv
  haveI : F.IsQuasicoherent := inferInstance
  exact (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app M ≪≫
    (asIso F.fromTildeΓ).symm ≪≫
    (tilde.functor Γ(Y, U)).mapIso
      (ArithCoh.ClosedImmersion.affineOpenSectionsLinearIso M U hU ≪≫ idealSectionsIso i U)

end ArithCoh.RelativeCanonical
