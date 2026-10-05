module

public import RequestProject.SerreLambda.SheafTensorFrameCoordinates

/-! The section-tensor extensionality consequence of the original sheafification
adjunction, proved with abstract morphisms before applying it to geometric maps. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.SerreLambda
variable {X : Scheme.{0}}

/-- Actual tensor-sheaf morphisms agree if they agree on every original pure
section tensor. No global surjectivity of the sheafification unit is assumed. -/
theorem sheafTensorSection_hom_ext {F G H : X.Modules}
    {f g : sheafTensor F G ⟶ H}
    (h : ∀ (W : X.Opens) (x : Γ(F, W)) (y : Γ(G, W)),
      f.app W (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y)) =
        g.app W (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y))) : f = g := by
  apply (sheafTensorHomEquiv F G H).injective
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  exact (sheafTensorSection_post f W.unop (x ⊗ₜ[Γ(X, W.unop)] y)).symm.trans
    ((h W.unop x y).trans
      (sheafTensorSection_post g W.unop (x ⊗ₜ[Γ(X, W.unop)] y)))

end ArithCoh.SerreLambda
