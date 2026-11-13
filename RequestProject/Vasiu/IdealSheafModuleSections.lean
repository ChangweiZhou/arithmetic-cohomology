module

public import RequestProject.Vasiu.IdealSheafModules
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

@[expose] public section

/-! # Affine sections of the actual ideal module sheaf

Evaluation preserves the kernel defining `IdealSheafData.toModules`.
The existing affine calculation for the original closed subscheme then
identifies its sections with the literal ideal in `IdealSheafData`.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- Evaluation of the actual kernel sheaf is the ordinary linear kernel. -/
def toModulesSectionsKernelIso (U : X.Opens) :
    I.toModules.val.obj (op U) ≅
      ModuleCat.of Γ(X, U)
        (LinearMap.ker (I.toSubschemeModules.val.app (op U)).hom) := by
  let F : X.Modules ⥤ ModuleCat Γ(X, U) :=
    SheafOfModules.evaluation X.ringCatSheaf (op U)
  letI : F.Additive := ⟨rfl⟩
  letI : PreservesLimitsOfShape WalkingParallelPair F :=
    SheafOfModules.evaluationPreservesLimitsOfShape.{u} (R := X.ringCatSheaf)
      WalkingParallelPair (op U)
  exact PreservesKernel.iso F I.toSubschemeModules ≪≫
    ModuleCat.kernelIsoKer (F.map I.toSubschemeModules)

/-- The affine linear kernel is exactly the original ideal datum. -/
theorem toSubschemeModules_ker (U : X.affineOpens) :
    LinearMap.ker (I.toSubschemeModules.val.app (op U.1)).hom =
      (I.ideal U : Submodule Γ(X, U.1) Γ(X, U.1)) := by
  change RingHom.ker (I.subschemeι.app U.1).hom = I.ideal U
  exact I.ker_subschemeι_app U

/-- Affine sections of the actual module sheaf are the literal affine ideal. -/
def toModulesSectionsIso (U : X.affineOpens) :
    I.toModules.val.obj (op U.1) ≅ ModuleCat.of Γ(X, U.1) (I.ideal U) :=
  I.toModulesSectionsKernelIso U.1 ≪≫
    (LinearEquiv.ofEq _ _ (I.toSubschemeModules_ker U)).toModuleIso

/-- The same affine comparison as a linear equivalence of section modules. -/
def toModulesSectionsEquiv (U : X.affineOpens) :
    Γ(I.toModules, U.1) ≃ₗ[Γ(X, U.1)] I.ideal U :=
  (I.toModulesSectionsIso U).toLinearEquiv

/-- The comparison to the ordinary kernel respects the canonical inclusion. -/
theorem toModulesSectionsKernelIso_hom_subtype (U : X.Opens) :
    (I.toModulesSectionsKernelIso U).hom ≫
      ModuleCat.ofHom (LinearMap.ker
        (I.toSubschemeModules.val.app (op U)).hom).subtype =
      I.toModulesι.val.app (op U) := by
  let F : X.Modules ⥤ ModuleCat Γ(X, U) :=
    SheafOfModules.evaluation X.ringCatSheaf (op U)
  letI : F.Additive := ⟨rfl⟩
  letI : PreservesLimitsOfShape WalkingParallelPair F :=
    SheafOfModules.evaluationPreservesLimitsOfShape.{u} (R := X.ringCatSheaf)
      WalkingParallelPair (op U)
  have h :
      ((PreservesKernel.iso F I.toSubschemeModules) ≪≫
        ModuleCat.kernelIsoKer (F.map I.toSubschemeModules)).hom ≫
          ModuleCat.ofHom (F.map I.toSubschemeModules).hom.ker.subtype =
        F.map (kernel.ι I.toSubschemeModules) := by
    rw [Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
      PreservesKernel.iso_hom, kernelComparison_comp_ι]
  exact h

/-- The affine section comparison sends a section to its actual image in O_X. -/
@[simp]
theorem toModulesSectionsEquiv_coe (U : X.affineOpens)
    (s : Γ(I.toModules, U.1)) :
    (I.toModulesSectionsEquiv U s : Γ(X, U.1)) = I.toModulesι.app U.1 s := by
  have h := ConcreteCategory.congr_hom
    (I.toModulesSectionsKernelIso_hom_subtype U.1) s
  simpa [toModulesSectionsEquiv, toModulesSectionsIso] using h

end AlgebraicGeometry.Scheme.IdealSheafData

-- (moved out of module) #print axioms AlgebraicGeometry.Scheme.IdealSheafData.toModulesSectionsEquiv
-- (moved out of module) #print axioms AlgebraicGeometry.Scheme.IdealSheafData.toModulesSectionsEquiv_coe
