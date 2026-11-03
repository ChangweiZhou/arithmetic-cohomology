module

public import RequestProject.DRR.Divisor.OriginalTensorAssociatorNormalization
public import RequestProject.DRR.Divisor.CanonicalTensorSymmetry

/-!
# Genuine nested sheaf-tensor interchange from ORIGINAL associator and swap

The original threefold associator is now normalized on genuine nested
sheafification units. The sheaf-level commutor is normalized on genuine
twofold tensor sections. Their composite is precisely the interchange
which occurs in the construction of the original double-Cartier kernel
isomorphism.

This module forms that composite on the ACTUAL nested sheafTensor objects:

  F tensor (G tensor H)  ---->  G tensor (F tensor H)

using the ORIGINAL frame-built associators, and the PROVED intrinsic
sheaf tensor commutor, with no replacement of either by a raw triple
presheaf tensor.

It proves directly that nested PURE original sections map by
  x tensor (y tensor z)  |--> y tensor (x tensor z).
This is the normalization needed for the original E/F double insertion
source square, not a hypothetical class-level symmetry. No arbitrary
line-unit scalar or freeness of global sections is assumed.

The theorem does not claim every global tensor-sheaf section is pure,
so equality of maps from tests on nested pure sections alone is NOT
yet a completed original kernel-inclusion square. That local-to-global
step and the original S6 supported quotient/Koszul comparison remain.

UNCOMPILED Lean source candidate. No axiom audit executed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.HorizontalIteration
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {X : Scheme.{0}}

/-- Genuine interchange of two ORIGINAL outer tensor factors in the
nested SHEAF-tensor product, using the unchanged original
frame-built associator and the exact canonical symmetry. -/
def originalNestedTensorSwap
    (F G H : X.Modules)
    (hF : LocallyRankOne F)
    (hG : LocallyRankOne G)
    (hH : LocallyRankOne H) :
    sheafTensor F (sheafTensor G H) ≅
      sheafTensor G (sheafTensor F H) :=
  (tensorAssocLineIso F G H hF hG hH).symm ≪≫
    sheafTensorIso (canonicalSheafTensorSwap F G) (Iso.refl H) ≪≫
      tensorAssocLineIso G F H hG hF hH

/-- The inverse of the ORIGINAL associator takes a genuine right-nested
pure sheaf tensor to the actual left-nested pure tensor. No claim
of global pure tensor surjectivity enters the proof. -/
theorem tensorAssocLineIso_inverse_section
    (F G H : X.Modules)
    (hF : LocallyRankOne F)
    (hG : LocallyRankOne G)
    (hH : LocallyRankOne H)
    (W : X.Opens)
    (x : Γ(F, W)) (y : Γ(G, W)) (z : Γ(H, W)) :
    (tensorAssocLineIso F G H hF hG hH).inv.app W
      (sheafTensorSection F (sheafTensor G H) W
        (x ⊗ₜ[Γ(X,W)]
          sheafTensorSection G H W (y ⊗ₜ[Γ(X,W)] z))) =
      sheafTensorSection (sheafTensor F G) H W
        (sheafTensorSection F G W
          (x ⊗ₜ[Γ(X,W)] y) ⊗ₜ[Γ(X,W)] z) := by
  let α := tensorAssocLineIso F G H hF hG hH
  apply (ConcreteCategory.bijective_of_isIso (α.hom.app W)).1
  calc
    α.hom.app W
      (α.inv.app W
        (sheafTensorSection F (sheafTensor G H) W
          (x ⊗ₜ[Γ(X,W)]
            sheafTensorSection G H W (y ⊗ₜ[Γ(X,W)] z)))) =
      sheafTensorSection F (sheafTensor G H) W
        (x ⊗ₜ[Γ(X,W)]
          sheafTensorSection G H W (y ⊗ₜ[Γ(X,W)] z)) := by
        change (α.inv.app W ≫ α.hom.app W) _ = _
        rw [← Scheme.Modules.Hom.comp_app, α.inv_hom_id]
        rfl
    _ = α.hom.app W
      (sheafTensorSection (sheafTensor F G) H W
        (sheafTensorSection F G W
          (x ⊗ₜ[Γ(X,W)] y) ⊗ₜ[Γ(X,W)] z)) :=
      (tensorAssocLineIso_section F G H hF hG hH W x y z).symm

/-- The ACTUAL nested module-sheaf tensor interchange maps an original
nested pure section by the literal swap x⊗(y⊗z) ↦ y⊗(x⊗z).
The proof uses BOTH original frame-built associators and the exact
sheafified commutor; the nested sheafification units are retained. -/
theorem originalNestedTensorSwap_section
    (F G H : X.Modules)
    (hF : LocallyRankOne F)
    (hG : LocallyRankOne G)
    (hH : LocallyRankOne H)
    (W : X.Opens)
    (x : Γ(F, W)) (y : Γ(G, W)) (z : Γ(H, W)) :
    (originalNestedTensorSwap F G H hF hG hH).hom.app W
      (sheafTensorSection F (sheafTensor G H) W
        (x ⊗ₜ[Γ(X,W)]
          sheafTensorSection G H W (y ⊗ₜ[Γ(X,W)] z))) =
      sheafTensorSection G (sheafTensor F H) W
        (y ⊗ₜ[Γ(X,W)]
          sheafTensorSection F H W (x ⊗ₜ[Γ(X,W)] z)) := by
  let α := tensorAssocLineIso F G H hF hG hH
  let β := tensorAssocLineIso G F H hG hF hH
  change
    β.hom.app W
      ((sheafTensorMap (canonicalSheafTensorSwap F G).hom
        (𝟙 H)).app W
        (α.inv.app W
          (sheafTensorSection F (sheafTensor G H) W
            (x ⊗ₜ[Γ(X,W)]
              sheafTensorSection G H W
                (y ⊗ₜ[Γ(X,W)] z))))) = _
  rw [tensorAssocLineIso_inverse_section F G H hF hG hH]
  rw [sheafTensorSection_map, canonicalSheafTensorSwap_tmul]
  exact tensorAssocLineIso_section G F H hG hF hH W y x z

end ArithCoh.DRR.Divisor
