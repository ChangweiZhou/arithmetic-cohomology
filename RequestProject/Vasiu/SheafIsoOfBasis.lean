import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # A sheaf morphism is an isomorphism when it is one on a basis

The inverse is constructed by extending the actual inverse natural
transformation on the basis. Both identities follow from basis extensionality.
-/

noncomputable section
universe u v w z
open CategoryTheory TopologicalSpace Opposite

namespace TopCat.Sheaf

variable {C : Type u} [Category.{v} C] {X : TopCat.{w}}
  {I : Type z} (B : I → Opens X) (hB : Opens.IsBasis (Set.range B))
  {F G : Sheaf C X} (f : F ⟶ G)

include hB in
theorem isIso_of_basis_components (h : ∀ i, IsIso (f.val.app (op (B i)))) :
    IsIso f := by
  let fb := Functor.whiskerLeft (inducedFunctor B).op f.val
  letI : ∀ i, IsIso (fb.app i) := fun i => h i.unop
  letI : IsIso fb := NatIso.isIso_of_isIso_app fb
  let g : G ⟶ F := ⟨restrictHomEquivHom G.val F hB (inv fb)⟩
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply CategoryTheory.Sheaf.hom_ext
    apply TopCat.Sheaf.hom_ext F.val F hB
    intro i
    change f.val.app (op (B i)) ≫
      (restrictHomEquivHom G.val F hB (inv fb)).app (op (B i)) = 𝟙 _
    rw [extend_hom_app]
    exact congrArg (fun t => t.app (op i)) (IsIso.hom_inv_id fb)
  · apply CategoryTheory.Sheaf.hom_ext
    apply TopCat.Sheaf.hom_ext G.val G hB
    intro i
    change (restrictHomEquivHom G.val F hB (inv fb)).app (op (B i)) ≫
      f.val.app (op (B i)) = 𝟙 _
    rw [extend_hom_app]
    exact congrArg (fun t => t.app (op i)) (IsIso.inv_hom_id fb)

end TopCat.Sheaf

#print axioms TopCat.Sheaf.isIso_of_basis_components
