module
public import RequestProject.RelativeCanonical.SheafTensor

/-! The original sheafification unit and its sectionwise naturality. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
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

end ArithCoh.SerreLambda
