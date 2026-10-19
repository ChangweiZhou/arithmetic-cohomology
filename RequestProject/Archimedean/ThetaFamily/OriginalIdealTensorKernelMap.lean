import RequestProject.Archimedean.ThetaFamily.OriginalClosedIdealInclusion
import RequestProject.SerreLambda.SheafTensorSectionCore
import RequestProject.DRR.Divisor.InsertionKernel

/-!
# The original ideal tensor maps to the original insertion kernel

The forward map is the kernel lift of literal ideal multiplication. Its
composite with the original insertion inclusion is exactly the original
ideal inclusion tensored with the coefficient, followed by the tensor unit.
This is the map consumed by the local-frame isomorphism proof; no tensor
exactness or supplied family comparison is assumed here.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily

variable {X D : Scheme.{0}}

private noncomputable local instance originalKernelPresheafMonoidal :
    MonoidalCategory (PresheafOfModules.{0} X.ringCatSheaf.val) :=
  PresheafOfModules.monoidalCategory (R := X.presheaf)

private theorem originalKernelLeftUnit_tmul (M : X.Modules) (W : X.Opens)
    (a : Γ(X, W)) (b : Γ(M, W)) :
    (sheafTensorLeftUnitIso M).hom.app W
      (sheafTensorSection (SheafOfModules.unit X.ringCatSheaf) M W
        (a ⊗ₜ[Γ(X, W)] b)) = a • b := by
  let A := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)
  have h :
      sheafTensorHomEquiv (SheafOfModules.unit X.ringCatSheaf) M M
        (sheafTensorLeftUnitIso M).hom =
      (MonoidalCategory.leftUnitor M.val).hom := by
    change A.homEquiv _ M
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
        (MonoidalCategory.leftUnitor M.val).hom ≫ A.counit.app M) = _
    exact (A.homEquiv _ M).apply_symm_apply
      (MonoidalCategory.leftUnitor M.val).hom
  rw [sheafTensorSection_post, h]
  change (MonoidalCategory.leftUnitor (M.val.obj (op W))).hom
      (a ⊗ₜ[Γ(X, W)] b) = a • b
  exact ModuleCat.MonoidalCategory.leftUnitor_hom_apply a b

private def originalIdealTensorMul (s : D ⟶ X) (M : X.Modules) :
    sheafTensor s.ker.toModules M ⟶ M :=
  sheafTensorMap s.ker.toModulesι (𝟙 M) ≫ (sheafTensorLeftUnitIso M).hom

private theorem originalIdealTensorMul_tmul (s : D ⟶ X) (M : X.Modules)
    (W : X.Opens) (a : Γ(s.ker.toModules, W)) (b : Γ(M, W)) :
    (originalIdealTensorMul s M).app W
      (sheafTensorSection s.ker.toModules M W (a ⊗ₜ[Γ(X, W)] b)) =
      (show Γ(X, W) from s.ker.toModulesι.app W a) • b := by
  change (sheafTensorLeftUnitIso M).hom.app W
      ((sheafTensorMap s.ker.toModulesι (𝟙 M)).app W
        (sheafTensorSection s.ker.toModules M W (a ⊗ₜ[Γ(X, W)] b))) = _
  rw [sheafTensorSection_map]
  exact originalKernelLeftUnit_tmul M W (s.ker.toModulesι.app W a) b

private theorem originalIdealTensorMul_unit (s : D ⟶ X) [IsClosedImmersion s]
    (M : X.Modules) :
    originalIdealTensorMul s M ≫
      (Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M = 0 := by
  apply sheafTensorSection_hom_ext
  intro W a b
  have hI : s.ker.toModulesι ≫ structureSheafMap s = 0 := by
    rw [← originalClosedIdealIso_inv_inclusion s, Category.assoc,
      immersionIdealInclusion_comp, comp_zero]
  have ha : s.app W (s.ker.toModulesι.app W a) = 0 := by
    have h := congrArg (fun f => f.app W a) hI
    exact h
  change ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M).app W
      ((originalIdealTensorMul s M).app W
        (sheafTensorSection s.ker.toModules M W (a ⊗ₜ[Γ(X, W)] b))) = 0
  rw [originalIdealTensorMul_tmul, Scheme.Modules.Hom.app_smul]
  change s.app W (s.ker.toModulesι.app W a) •
      (show Γ((Scheme.Modules.pullback s).obj M, s ⁻¹ᵁ W) from
        ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M).app W b) = 0
  rw [ha, zero_smul]

/-- Literal ideal multiplication, factored through the actual adjunction
kernel. The coefficient and original ideal modules are unchanged. -/
def originalIdealTensorKernelMap (s : D ⟶ X) [IsClosedImmersion s]
    (M : X.Modules) :
    sheafTensor s.ker.toModules M ⟶ twistDown s M :=
  kernel.lift ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M)
    (originalIdealTensorMul s M) (originalIdealTensorMul_unit s M)

/-- The constructed kernel map preserves the literal original ideal and
insertion inclusions; no comparison square is supplied as an input. -/
theorem originalIdealTensorKernelMap_inclusion (s : D ⟶ X) [IsClosedImmersion s]
    (M : X.Modules) :
    originalIdealTensorKernelMap s M ≫ (insertionSequence s M).f =
      sheafTensorMap s.ker.toModulesι (𝟙 M) ≫ (sheafTensorLeftUnitIso M).hom := by
  exact kernel.lift_ι _ _ _

end ArithCoh.Archimedean.ThetaFamily
