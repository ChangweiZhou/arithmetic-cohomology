module

public import RequestProject.RelativeCanonical.SheafTensor

/-! Exact original section-unit, naturality and adjunction-extensionality cut.
No global tensor-section surjectivity is asserted. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical
open scoped TensorProduct
namespace ArithCoh.SerreLambda
variable {X : Scheme.{0}}

/-- The original sheafification unit on actual section tensors. -/
def sheafTensorSection (F G : X.Modules) (W : X.Opens) :
    Γ(F, W) ⊗[Γ(X, W)] Γ(G, W) →ₗ[Γ(X, W)] Γ(sheafTensor F G, W) :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
    (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) F.val G.val)).app (op W)).hom

/-- Evaluation of an actual tensor-sheaf morphism on the unit is its
prescribed sectionwise tensor morphism under the original adjunction. -/
theorem sheafTensorSection_post {F G H : X.Modules} (f : sheafTensor F G ⟶ H)
    (W : X.Opens) (z : Γ(F, W) ⊗[Γ(X, W)] Γ(G, W)) :
    f.app W (sheafTensorSection F G W z) =
      ((sheafTensorHomEquiv F G H f).app (op W)) z := by
  change _ = (((PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.val)).homEquiv _ _ f).app (op W)) z
  rfl

/-- The actual sheaf tensor morphism sends pure section tensors to the
pure tensors of the original section maps. -/
theorem sheafTensorSection_map {F F' G G' : X.Modules}
    (f : F ⟶ F') (g : G ⟶ G') (W : X.Opens) (x : Γ(F, W)) (y : Γ(G, W)) :
    (sheafTensorMap f g).app W (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y)) =
      sheafTensorSection F' G' W (f.app W x ⊗ₜ[Γ(X, W)] g.app W y) := by
  have h := congrArg (fun k => ((k.app (op W)).hom) (x ⊗ₜ[Γ(X, W)] y))
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.naturality
      (PresheafOfModules.Monoidal.tensorHom f.val g.val))
  exact h.symm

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

