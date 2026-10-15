module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentOriginalExactRow
public import RequestProject.DRR.Divisor.TwistTensorSectionNormalization
public import RequestProject.SerreLambda.SheafTensorSectionCore

/-!
# Normalize the SAME original vertical insertion against DRR multiplication

The previous file constructs the exact native kernel row for the original
component. This file compares its first map to the independently constructed
positive insertion defined by the actual ideal-to-O inclusion.

No horizontal finite-flat hypotheses enter. The comparison is reduced to
the existing DRR theorem twistDownIdealTensorIso_section_mul and the literal
unit scalar action on the sheaf tensor. The true original closed subscheme
j=(i.ker).subschemeι has I.toModules definitionally equal to
immersionIdealSheaf j, with the SAME inclusion.

No theorem here asserts a vanishing of H¹ of the proper component.
Source candidate only; no Lean/kernel verification.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  NumberField TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

/-- The original sheaf tensor left unitor evaluates the sheafification
image of r⊗s as scalar multiplication r•s, with no hidden scalar. -/
theorem originalSheafTensor_leftUnit_section
    {X : Scheme.{0}} (M : X.Modules)
    (W : X.Opens) (r : Γ(X,W)) (s : Γ(M,W)) :
    (sheafTensorLeftUnitIso M).hom.app W
      (ArithCoh.SerreLambda.sheafTensorSection
        (SheafOfModules.unit X.ringCatSheaf) M W
        (r ⊗ₜ[Γ(X,W)] s)) = r • s := by
  have hAdj :
      sheafTensorHomEquiv (SheafOfModules.unit X.ringCatSheaf) M M
        (sheafTensorLeftUnitIso M).hom =
      (CategoryTheory.MonoidalCategory.leftUnitor M.val).hom := by
    let A := PresheafOfModules.sheafificationAdjunction
      (𝟙 X.ringCatSheaf.val)
    change A.homEquiv _ _
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
        (CategoryTheory.MonoidalCategory.leftUnitor M.val).hom ≫
          A.counit.app M) =
        (CategoryTheory.MonoidalCategory.leftUnitor M.val).hom
    exact (A.homEquiv _ M).apply_symm_apply
      (CategoryTheory.MonoidalCategory.leftUnitor M.val).hom
  have h := ArithCoh.SerreLambda.sheafTensorSection_post
    (sheafTensorLeftUnitIso M).hom W (r ⊗ₜ[Γ(X,W)] s)
  rw [hAdj] at h
  change _ = ((CategoryTheory.MonoidalCategory.leftUnitor
    (M.val.obj (op W))).hom)
      (r ⊗ₜ[Γ(X,W)] s) at h
  simpa only [ModuleCat.MonoidalCategory.leftUnitor_hom_apply] using h

/-- DRR's genuine negative-twist kernel inclusion and the original
ideal-to-unit tensor multiplication coincide as O_X-module sheaf
morphisms, not just on an auxiliary affine coordinate ring. -/
theorem originalNativeIdeal_tensorInclusion_eq_kernelInclusion
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (M : X.Modules) (hM : LocallyRankOne M) :
    sheafTensorMap I.toModulesι (𝟙 M) ≫
      (sheafTensorLeftUnitIso M).hom =
    (ArithCoh.DRR.Divisor.twistDownIdealTensorIso I.subschemeι M hM).hom ≫
      (ArithCoh.DRR.Divisor.insertionSequence I.subschemeι M).f := by
  let j := I.subschemeι
  let f : sheafTensor I.toModules M ⟶ M :=
    sheafTensorMap I.toModulesι (𝟙 M) ≫ (sheafTensorLeftUnitIso M).hom
  let g : sheafTensor I.toModules M ⟶ M :=
    (ArithCoh.DRR.Divisor.twistDownIdealTensorIso j M hM).hom ≫
      (ArithCoh.DRR.Divisor.insertionSequence j M).f
  change f = g
  apply (sheafTensorHomEquiv I.toModules M M).injective
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  let z := a ⊗ₜ[Γ(X,W.unop)] b
  have hf : f.app W.unop
        (ArithCoh.SerreLambda.sheafTensorSection I.toModules M W.unop z) =
      I.toModulesι.app W.unop a • b := by
    change (sheafTensorLeftUnitIso M).hom.app W.unop
      ((sheafTensorMap I.toModulesι (𝟙 M)).app W.unop
        (ArithCoh.SerreLambda.sheafTensorSection I.toModules M W.unop z)) = _
    rw [ArithCoh.SerreLambda.sheafTensorSection_map]
    exact originalSheafTensor_leftUnit_section M W.unop
      (I.toModulesι.app W.unop a) b
  have hg : g.app W.unop
        (ArithCoh.SerreLambda.sheafTensorSection I.toModules M W.unop z) =
      I.toModulesι.app W.unop a • b := by
    simpa only [g, j] using
      (ArithCoh.DRR.Divisor.twistDownIdealTensorIso_section_mul
        I.subschemeι M hM W.unop a b)
  calc
    ((sheafTensorHomEquiv I.toModules M M f).app W) z =
        f.app W.unop
          (ArithCoh.SerreLambda.sheafTensorSection I.toModules M W.unop z) :=
      (ArithCoh.SerreLambda.sheafTensorSection_post f W.unop z).symm
    _ = I.toModulesι.app W.unop a • b := hf
    _ = g.app W.unop
        (ArithCoh.SerreLambda.sheafTensorSection I.toModules M W.unop z) := hg.symm
    _ = ((sheafTensorHomEquiv I.toModules M M g).app W) z :=
      ArithCoh.SerreLambda.sheafTensorSection_post g W.unop z

end ArithCoh.Faltings.Calculus
