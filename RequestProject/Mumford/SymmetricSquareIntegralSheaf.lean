module

public import RequestProject.Mumford.SymmetricSquareIntegralTransitions
public import RequestProject.TwistGeneration.AffineKernels
public import RequestProject.ClosedImmersion.AffinePushforward

/-!
# The genuine affine sheaf quotient and twisted diagonal comparison

On `Spec B`, the associated-module construction sends the original constant
inclusion to its actual sheaf cokernel and sends the original twisted
diagonal action defect to its actual sheaf kernel. Preservation of kernels
comes from the repository's localization proof, and preservation of
cokernels comes from the actual tilde adjunction. Their comparison is the
sheafification of the already constructed integral difference map.

All-open section normalization and the actual affine coordinate-transition
square retain the original maps. The cover algebra's associated module is
also identified with the actual pushforward of the structure sheaf along
the original affine symmetric-square cover. No global descent is assumed.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace ArithCoh.Mumford.SymmetricSquareIntegralSheaf

open SymmetricSquareChart SymmetricSquareAntiLine SymmetricSquareAffineCover
  SymmetricSquareIntegralQuotient SymmetricSquareIntegralDiagonal
  SymmetricSquareIntegralTransitions

variable (R : Type) [CommRing R]

abbrev baseRing := CommRingCat.of (CoefficientRing R)
abbrev coverModule := ModuleCat.of (CoefficientRing R) (CoverRing R)
abbrev constantModule := ModuleCat.of (CoefficientRing R) (constants R)
abbrev quotientModule := ModuleCat.of (CoefficientRing R) (IntegralQuotient R)
abbrev idealModule := ModuleCat.of (CoefficientRing R) (diagonalModule R)
abbrev fixedModule := ModuleCat.of (CoefficientRing R) (twistedFixed R)

def constantInclusion : constantModule R ⟶ coverModule R :=
  ModuleCat.ofHom (constants R).subtype

def quotientProjection : coverModule R ⟶ quotientModule R :=
  ModuleCat.ofHom (constants R).mkQ

def fixedInclusion : fixedModule R ⟶ idealModule R :=
  ModuleCat.ofHom (twistedFixed R).subtype

def actionDefect : idealModule R ⟶ idealModule R :=
  ModuleCat.ofHom (twistedAction R - LinearMap.id)

def moduleQuotientIso : cokernel (constantInclusion R) ≅ quotientModule R :=
  ModuleCat.cokernelIsoRangeQuotient (constantInclusion R) ≪≫
    (Submodule.quotEquivOfEq _ _ (Submodule.range_subtype (constants R))).toModuleIso

theorem moduleQuotientIso_projection :
    cokernel.π (constantInclusion R) ≫ (moduleQuotientIso R).hom = quotientProjection R := by
  simp only [moduleQuotientIso, Iso.trans_hom, ← Category.assoc,
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change Submodule.quotEquivOfEq _ _ (Submodule.range_subtype (constants R))
    (Submodule.Quotient.mk z) = Submodule.Quotient.mk z
  rfl

def moduleFixedIso : kernel (actionDefect R) ≅ fixedModule R :=
  ModuleCat.kernelIsoKer (actionDefect R)

theorem moduleFixedIso_inclusion :
    (moduleFixedIso R).hom ≫ fixedInclusion R = kernel.ι (actionDefect R) :=
  ModuleCat.kernelIsoKer_hom_ker_subtype (actionDefect R)

abbrev coverSheaf := tilde (R := baseRing R) (coverModule R)
abbrev constantSheaf := tilde (R := baseRing R) (constantModule R)
abbrev quotientSheaf := tilde (R := baseRing R) (quotientModule R)
abbrev idealSheaf := tilde (R := baseRing R) (idealModule R)
abbrev fixedSheaf := tilde (R := baseRing R) (fixedModule R)

def constantSheafInclusion : constantSheaf R ⟶ coverSheaf R :=
  (tilde.functor (baseRing R)).map (constantInclusion R)

def quotientSheafProjection : coverSheaf R ⟶ quotientSheaf R :=
  (tilde.functor (baseRing R)).map (quotientProjection R)

def fixedSheafInclusion : fixedSheaf R ⟶ idealSheaf R :=
  (tilde.functor (baseRing R)).map (fixedInclusion R)

def sheafActionDefect : idealSheaf R ⟶ idealSheaf R :=
  (tilde.functor (baseRing R)).map (actionDefect R)

local instance : PreservesFiniteLimits (tilde.functor (baseRing R)) :=
  ArithCoh.TwistGeneration.tilde_preservesFiniteLimits (R := baseRing R)

local instance : (tilde.functor (baseRing R)).IsLeftAdjoint :=
  (tilde.adjunction (R := baseRing R)).isLeftAdjoint

local instance : (tilde.functor (baseRing R)).PreservesZeroMorphisms where
  map_zero _ _ := tilde.map_zero

/-- The associated quotient is the actual cokernel of the actual constant sheaf map. -/
def sheafQuotientIso : cokernel (constantSheafInclusion R) ≅ quotientSheaf R :=
  (PreservesCokernel.iso (tilde.functor (baseRing R)) (constantInclusion R)).symm ≪≫
    (tilde.functor (baseRing R)).mapIso (moduleQuotientIso R)

@[reassoc] theorem sheafQuotientIso_projection :
    cokernel.π (constantSheafInclusion R) ≫ (sheafQuotientIso R).hom =
      quotientSheafProjection R := by
  change cokernel.π ((tilde.functor (baseRing R)).map (constantInclusion R)) ≫
    ((PreservesCokernel.iso (tilde.functor (baseRing R)) (constantInclusion R)).inv ≫
      (tilde.functor (baseRing R)).map (moduleQuotientIso R).hom) = _
  rw [← PreservesCokernel.π_iso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp, moduleQuotientIso_projection]
  rfl

/-- The associated fixed module is the actual sheaf kernel of the original action defect. -/
def sheafFixedIso : kernel (sheafActionDefect R) ≅ fixedSheaf R :=
  (PreservesKernel.iso (tilde.functor (baseRing R)) (actionDefect R)).symm ≪≫
    (tilde.functor (baseRing R)).mapIso (moduleFixedIso R)

@[reassoc] theorem sheafFixedIso_inclusion :
    (sheafFixedIso R).hom ≫ fixedSheafInclusion R = kernel.ι (sheafActionDefect R) := by
  change (PreservesKernel.iso (tilde.functor (baseRing R)) (actionDefect R)).inv ≫
    (tilde.functor (baseRing R)).map (moduleFixedIso R).hom ≫
      (tilde.functor (baseRing R)).map (fixedInclusion R) = _
  rw [← Functor.map_comp, moduleFixedIso_inclusion, PreservesKernel.iso_inv_ι]
  rfl

def quotientDifferenceSheafIso : quotientSheaf R ≅ fixedSheaf R :=
  (tilde.functor (baseRing R)).mapIso (quotientToFixed R).toModuleIso

/-- The actual sheaf cokernel and twisted diagonal kernel are isomorphic. -/
def integralSheafComparison :
    cokernel (constantSheafInclusion R) ≅ kernel (sheafActionDefect R) :=
  sheafQuotientIso R ≪≫ quotientDifferenceSheafIso R ≪≫ (sheafFixedIso R).symm

def differenceIdealMap : CoverRing R →ₗ[CoefficientRing R] diagonalModule R :=
  (differenceMap R).codRestrict (diagonalModule R) fun z => by
    change z - star z ∈ diagonalIdeal R
    rw [difference_factor]
    exact ((anti_diagonal_iff R (z.im • antiGenerator R)).mpr
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))).1

theorem moduleDifference_factorization :
    quotientProjection R ≫ (quotientToFixed R).toModuleIso.hom ≫ fixedInclusion R =
      ModuleCat.ofHom (differenceIdealMap R) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  exact quotientToFixed_mk R z

theorem sheafDifference_factorization :
    quotientSheafProjection R ≫ (quotientDifferenceSheafIso R).hom ≫ fixedSheafInclusion R =
      (tilde.functor (baseRing R)).map (ModuleCat.ofHom (differenceIdealMap R)) := by
  change (tilde.functor (baseRing R)).map (quotientProjection R) ≫
    (tilde.functor (baseRing R)).map (quotientToFixed R).toModuleIso.hom ≫
      (tilde.functor (baseRing R)).map (fixedInclusion R) = _
  rw [← Functor.map_comp, ← Functor.map_comp, moduleDifference_factorization]

/-- The actual categorical sheaf comparison has precisely the original
`z-star z` map after the actual cokernel projection and kernel inclusion. -/
theorem integralSheafComparison_difference :
    cokernel.π (constantSheafInclusion R) ≫ (integralSheafComparison R).hom ≫
      kernel.ι (sheafActionDefect R) =
      (tilde.functor (baseRing R)).map (ModuleCat.ofHom (differenceIdealMap R)) := by
  rw [integralSheafComparison, Iso.trans_hom, Iso.trans_hom]
  rw [← sheafFixedIso_inclusion]
  simp only [Category.assoc, Iso.symm_hom, Iso.inv_hom_id_assoc]
  rw [sheafQuotientIso_projection_assoc, sheafDifference_factorization]

/-- The genuine sheaf isomorphism has the original module map on every open. -/
theorem quotientDifferenceSheafIso_toOpen (U : (coefficientScheme R).Opens) :
    tilde.toOpen (R := baseRing R) (quotientModule R) U ≫
      (modulesSpecToSheaf.map (quotientDifferenceSheafIso R).hom).val.app (op U) =
        (quotientToFixed R).toModuleIso.hom ≫ tilde.toOpen (R := baseRing R) (fixedModule R) U :=
  tilde.toOpen_map_app _ U

def coefficientMap : baseRing R ⟶ CommRingCat.of (CoverRing R) :=
  CommRingCat.ofHom (algebraMap (CoefficientRing R) (CoverRing R))

def restrictedCoverEquiv :
    (ModuleCat.restrictScalars (coefficientMap R).hom).obj (ModuleCat.of (CoverRing R) (CoverRing R))
      ≃ₗ[CoefficientRing R] CoverRing R where
  toFun z := z
  invFun z := z
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' b z := by
    change algebraMap (CoefficientRing R) (CoverRing R) b * (show CoverRing R from z) =
      b • (show CoverRing R from z)
    exact (Algebra.smul_def b (show CoverRing R from z)).symm

def affinePushforwardTildeIso {B A : CommRingCat.{0}} (φ : B ⟶ A) (M : ModuleCat A) :
    (Scheme.Modules.pushforward (Spec.map φ)).obj (tilde M) ≅
      tilde ((ModuleCat.restrictScalars φ.hom).obj M) := by
  let P := (Scheme.Modules.pushforward (Spec.map φ)).obj (tilde M)
  haveI : IsIso P.fromTildeΓ := isIso_fromTildeΓ_pushforward φ (tilde M)
  exact (asIso P.fromTildeΓ).symm ≪≫ (tilde.functor B).mapIso
    (ArithCoh.ClosedImmersion.affinePushforwardSectionsIso φ (tilde M) ≪≫
      (ModuleCat.restrictScalars φ.hom).mapIso (tilde.isoTop M).symm)

abbrev coverPushforward := (Scheme.Modules.pushforward (affineCover R)).obj
  (tilde (ModuleCat.of (CoverRing R) (CoverRing R)))

/-- This uses the actual original affine cover, rather than an unrelated
associated module declared to represent its structure-sheaf pushforward. -/
def coverPushforwardIso : coverPushforward R ≅ coverSheaf R :=
  affinePushforwardTildeIso (coefficientMap R) (ModuleCat.of (CoverRing R) (CoverRing R)) ≪≫
    (tilde.functor (baseRing R)).mapIso (restrictedCoverEquiv R).toModuleIso

def coverStructurePushforwardIso :
    (Scheme.Modules.pushforward (affineCover R)).obj
      (SheafOfModules.unit (coverScheme R).ringCatSheaf) ≅ coverSheaf R :=
  (Scheme.Modules.pushforward (affineCover R)).mapIso
    (tildeSelf (R := CommRingCat.of (CoverRing R))).symm ≪≫ coverPushforwardIso R

variable (u : (CoefficientRing R)ˣ) (v : CoefficientRing R)

abbrev changedQuotientModule := ModuleCat.of (CoefficientRing R) (ChangedQuotient R u v)
abbrev changedQuotientSheaf := tilde (R := baseRing R) (changedQuotientModule R u v)

def quotientTransitionSheafIso : changedQuotientSheaf R u v ≅ quotientSheaf R :=
  (tilde.functor (baseRing R)).mapIso (quotientTransitionEquiv R u v).toModuleIso

def changedDifferenceModule : changedQuotientModule R u v ⟶ fixedModule R :=
  ModuleCat.ofHom ((quotientToFixed R).toLinearMap.comp (quotientTransition R u v))

theorem moduleTransition_difference :
    (quotientTransitionEquiv R u v).toModuleIso.hom ≫ (quotientToFixed R).toModuleIso.hom =
      changedDifferenceModule R u v := rfl

/-- The actual coordinate-transition square commutes as morphisms of sheaves. -/
theorem quotientDifferenceSheafIso_transition :
    (quotientTransitionSheafIso R u v).hom ≫ (quotientDifferenceSheafIso R).hom =
      (tilde.functor (baseRing R)).map (changedDifferenceModule R u v) := by
  simp only [quotientTransitionSheafIso, quotientDifferenceSheafIso, Functor.mapIso_hom]
  rw [← Functor.map_comp, moduleTransition_difference]

theorem changedDifferenceModule_mk (z : ChangedRing R u v) :
    (changedDifferenceModule R u v (Submodule.Quotient.mk z)).val.val =
      toOriginal R u v (z - star z) :=
  quotientToFixed_transition R u v z

/-- The normalization of the actual transition is valid on every open. -/
theorem quotientTransitionSheafIso_toOpen (U : (coefficientScheme R).Opens) :
    tilde.toOpen (R := baseRing R) (changedQuotientModule R u v) U ≫
      (modulesSpecToSheaf.map (quotientTransitionSheafIso R u v).hom).val.app (op U) =
        (quotientTransitionEquiv R u v).toModuleIso.hom ≫
          tilde.toOpen (R := baseRing R) (quotientModule R) U :=
  tilde.toOpen_map_app _ U

end ArithCoh.Mumford.SymmetricSquareIntegralSheaf
