module

public import RequestProject.Archimedean.AffineModuleSectionComparison
public import RequestProject.Archimedean.AffineQuasicoherentRestriction
public import RequestProject.RelativeCanonical.ConormalSheaf
public import RequestProject.RelativeCanonical.AffinePullback
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public section

/-! The affine model of the original kernel ideal and its actual pullback.
The restriction and kernel comparisons are the maps used in IdealSections,
AffineIdealModel and GlobalConormalCharts at arithmetic-cohomology commit
123b6877b7e473b8701d36c5a635819bbdf3ed4b. Distinct names allow these narrow
consumers to coexist with those original modules. Quasicoherence is explicit
at this stage; it is not inferred from a desired conormal frame. -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean

variable {X Y : Scheme.{u}} (i : X ⟶ Y)

def originalIdealSectionsIso (U : Y.Opens) :
    ModuleCat.of Γ(Y, U) Γ(immersionIdealSheaf i, U) ≅
      ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom) :=
  PreservesKernel.iso (SheafOfModules.evaluation Y.ringCatSheaf (op U))
      (structureSheafMap i) ≪≫
    ModuleCat.kernelIsoKer ((SheafOfModules.evaluation Y.ringCatSheaf (op U)).map
      (structureSheafMap i))

variable [(immersionIdealSheaf i).IsQuasicoherent]

def originalIdealAffineTildeIso (U : Y.Opens) (hU : IsAffineOpen U) :
    (immersionIdealSheaf i).restrict hU.fromSpec ≅
      tilde (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)) := by
  let M := immersionIdealSheaf i
  let F := (M.restrict U.ι).restrict hU.isoSpec.inv
  haveI := originalRestriction_isQuasicoherent M U.ι
  haveI := originalRestriction_isQuasicoherent (M.restrict U.ι) hU.isoSpec.inv
  haveI : F.IsQuasicoherent := inferInstance
  exact (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app M ≪≫
    (asIso F.fromTildeΓ).symm ≪≫
    (tilde.functor Γ(Y, U)).mapIso
      (originalAffineSectionsLinearIso M U hU ≪≫ originalIdealSectionsIso i U)

variable [IsClosedImmersion i]

/-- The original global conormal, on the actual affine source, is the tilde
of scalar extension of the original kernel ideal along the actual chart map. -/
def originalConormalAffineTensorIso (U : Y.Opens) (hU : IsAffineOpen U) :
    (immersionConormalSheaf i).restrict (hU.preimage i).fromSpec ≅
      tilde ((ModuleCat.extendScalars (i.app U).hom).obj
        (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))) := by
  let I := immersionIdealSheaf i
  let g := (hU.preimage i).fromSpec
  have hsquare : g ≫ i = Spec.map (i.app U) ≫ hU.fromSpec := by
    simpa only [Scheme.Hom.appLE_eq_app] using
      (IsAffineOpen.SpecMap_appLE_fromSpec i hU (hU.preimage i) le_rfl).symm
  exact (Scheme.Modules.restrictFunctorIsoPullback g).app (immersionConormalSheaf i) ≪≫
    (Scheme.Modules.pullbackComp g i).app I ≪≫
    (Scheme.Modules.pullbackCongr hsquare).app I ≪≫
    (Scheme.Modules.pullbackComp (Spec.map (i.app U)) hU.fromSpec).symm.app I ≪≫
    (Scheme.Modules.pullback (Spec.map (i.app U))).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).symm.app I ≪≫
        originalIdealAffineTildeIso i U hU) ≪≫
    (affineTildePullbackIso (i.app U)).app
      (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))

end ArithCoh.Archimedean
