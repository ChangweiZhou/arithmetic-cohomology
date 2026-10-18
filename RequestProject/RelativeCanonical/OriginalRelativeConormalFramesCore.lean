module

public import RequestProject.RelativeCanonical.ConormalChartFrameCore
public import RequestProject.RelativeCanonical.AffineSourceConormal
public import RequestProject.ClosedImmersion.ClosedImmersionPushforwardQuasicoherentCore
public import RequestProject.ClosedImmersion.AffineOpenSectionsCore
public import RequestProject.TwistGeneration.AffineDenominators
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

@[expose] public section

/-! The original RelativeCanonical conormal chart maps and original arithmetic
frames. The three comparison bodies are unchanged; the arithmetic ideal's QC
instance is now derived by the checked general closed-immersion theorem. -/
noncomputable section

section OriginalIdealSections

/-! The sections of the actual kernel ideal sheaf are the kernel ideal of the
actual structure-sheaf map. The comparison is induced by preservation of kernels. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace ArithCoh.RelativeCanonical
universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)

/-- Actual sections of the ideal sheaf agree linearly with the actual chart kernel. -/
def idealSectionsIso (U : Y.Opens) :
    ModuleCat.of Γ(Y, U) Γ(immersionIdealSheaf i, U) ≅
      ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom) :=
  PreservesKernel.iso (SheafOfModules.evaluation Y.ringCatSheaf (op U)) (structureSheafMap i) ≪≫
    ModuleCat.kernelIsoKer ((SheafOfModules.evaluation Y.ringCatSheaf (op U)).map
      (structureSheafMap i))

end ArithCoh.RelativeCanonical

end OriginalIdealSections

section OriginalAffineIdealModel

/-! The actual global ideal sheaf has the actual embedding kernel as its affine
tilde model. Quasicoherence is an explicit helper premise, discharged separately
for the arithmetic-surface embedding. -/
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

end OriginalAffineIdealModel

section OriginalGlobalConormalCharts

/-! Actual comparison of the global conormal sheaf with the equation-normalized
finite-free chart sheaves. All maps come from pullback, restriction and the actual
embedding kernel; quasicoherence is an explicit helper premise. -/
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
  [(immersionIdealSheaf i).IsQuasicoherent]

/-- The actual global conormal on the source affine Spec is the transported I/I² sheaf. -/
def conormalAffineSpecIso (U : Y.Opens) (hU : IsAffineOpen U) :
    (immersionConormalSheaf i).restrict (hU.preimage i).fromSpec ≅
      (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom
          (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).obj
        (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
          (RingHom.ker (i.app U).hom).Cotangent)) := by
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
        idealAffineTildeIso i U hU) ≪≫
    affineSourceConormalIso (i.app U) (i.app_surjective U hU)

namespace RegularImmersionAtlas
variable {i} {c : ℕ} (A : RegularImmersionAtlas i c)

/-- The actual global conormal restricts to the constructed actual chart conormal. -/
def globalConormalChartIso (j : A.ι) :
    (immersionConormalSheaf i).restrict (i ⁻¹ᵁ A.U j).ι ≅ A.conormalSheaf j := by
  let V := i ⁻¹ᵁ A.U j
  let hV := (A.affine j).preimage i
  let F := immersionConormalSheaf i
  let G := (Scheme.Modules.pullback
    (Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).obj
    (A.quotientConormalSheaf j)
  have e : F.restrict hV.fromSpec ≅ G := conormalAffineSpecIso i (A.U j) (A.affine j)
  exact ((Scheme.Modules.restrictFunctorCongr
      (show hV.isoSpec.hom ≫ hV.fromSpec = V.ι by
        simp only [V, IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).app F).symm ≪≫
    (Scheme.Modules.restrictFunctorComp hV.isoSpec.hom hV.fromSpec).app F ≪≫
    (Scheme.Modules.restrictFunctor hV.isoSpec.hom).mapIso e ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback hV.isoSpec.hom).app G ≪≫
    (Scheme.Modules.pullbackComp hV.isoSpec.hom
      (Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).app
      (A.quotientConormalSheaf j)

/-- The global conormal has actual local frames of the required codimension. -/
def globalConormalFrame (j : A.ι) :
    (immersionConormalSheaf i).restrict (i ⁻¹ᵁ A.U j).ι ≅
      SheafOfModules.free (R := (i ⁻¹ᵁ A.U j).toScheme.ringCatSheaf) (Fin c) :=
  A.globalConormalChartIso j ≪≫ A.conormalSheafFreeIso j

end RegularImmersionAtlas
end ArithCoh.RelativeCanonical

end OriginalGlobalConormalCharts

section OriginalArithmeticConormalFrames

/-! The actual global conormal of an lci arithmetic surface is finite locally
free of precisely the prescribed codimension, with equation-normalized frames. -/
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
namespace ArithCoh.RelativeCanonical
variable {K : Type} [Field K] [NumberField K]

def LocallyFreeRank {X : Scheme.{0}} (F : X.Modules) (r : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin r))

/-- Actual global conormal frames; every helper quasicoherence premise is discharged. -/
def arithmeticConormalFrame (C : LCIProjectiveFlatRelativeCurve K)
    (j : C.regularImmersion.ι) :
    (immersionConormalSheaf C.embedding).restrict (C.embedding ⁻¹ᵁ C.regularImmersion.U j).ι ≅
      SheafOfModules.free
        (R := (C.embedding ⁻¹ᵁ C.regularImmersion.U j).toScheme.ringCatSheaf) (Fin C.codimension) := by
  letI := C.closed
  haveI := ArithCoh.RelativeCanonical.immersionIdealSheaf_isQuasicoherent_of_isClosedImmersion C.embedding
  exact C.regularImmersion.globalConormalFrame j

/-- The actual conormal sheaf is finite locally free, with no freeness conclusion assumed. -/
theorem arithmeticConormal_locallyFree (C : LCIProjectiveFlatRelativeCurve K) :
    LocallyFreeRank (immersionConormalSheaf C.embedding) C.codimension := by
  intro x
  have hx : x ∈ ⨆ j, C.embedding ⁻¹ᵁ C.regularImmersion.U j := by
    rw [C.regularImmersion.cover]
    trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  exact ⟨_, hj, ⟨arithmeticConormalFrame C j⟩⟩

/-- The recorded geometric codimension really equals N−1. -/
theorem arithmeticConormal_rank (C : LCIProjectiveFlatRelativeCurve K) :
    C.codimension = C.dimension - 1 := by
  rw [← C.codimension_add_one]
  simp

end ArithCoh.RelativeCanonical

end OriginalArithmeticConormalFrames
