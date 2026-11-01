module

public import RequestProject.BaseLinear.SchemeActionCore

/-! Exact original linear map on cohomology induced by a module-sheaf
isomorphism. Source candidate pending prerequisite validation. -/
@[expose] public section
noncomputable section
universe u
namespace ArithCoh.PNCoh
open AlgebraicGeometry CategoryTheory Opposite ArithCoh.Curves ArithCoh.SheafCoh

/-- A morphism of `𝒪_X`-modules commutes with the base-ring action. -/
lemma toSheaf_map_baseAct_comm {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : R →+* Γ(X, ⊤))
    {L L' : X.Modules} (ψ : L ⟶ L') (r : R) :
    baseAct φ L r ≫ (SheafOfModules.toSheaf _).map ψ =
      (SheafOfModules.toSheaf _).map ψ ≫ baseAct φ L' r := by
  apply Sheaf.hom_ext; ext W s
  exact Scheme.Modules.Hom.app_smul ψ (baseSec φ W.unop r) s

/-- An isomorphism of `𝒪_X`-modules induces an `R`-linear equivalence on sheaf cohomology. -/
def HR_linearEquiv_of_iso {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : R →+* Γ(X, ⊤))
    {L L' : X.Modules} (e : L ≅ L') (q : ℕ) : HR φ L q ≃ₗ[R] HR φ L' q :=
  LinearEquiv.ofLinear
    (H'mapR (baseAction φ L) (baseAction φ L') ((SheafOfModules.toSheaf _).map e.hom)
      (toSheaf_map_baseAct_comm φ e.hom) q ⊤)
    (H'mapR (baseAction φ L') (baseAction φ L) ((SheafOfModules.toSheaf _).map e.inv)
      (toSheaf_map_baseAct_comm φ e.inv) q ⊤)
    (by
      ext x
      change H'map _ q ⊤ (H'map _ q ⊤ x) = x
      rw [← H'map_comp, ← CategoryTheory.Functor.map_comp, e.inv_hom_id,
        CategoryTheory.Functor.map_id, H'map_id])
    (by
      ext x
      change H'map _ q ⊤ (H'map _ q ⊤ x) = x
      rw [← H'map_comp, ← CategoryTheory.Functor.map_comp, e.hom_inv_id,
        CategoryTheory.Functor.map_id, H'map_id])

end ArithCoh.PNCoh
