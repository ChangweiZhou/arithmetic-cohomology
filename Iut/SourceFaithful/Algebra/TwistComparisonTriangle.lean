import Mathlib.CategoryTheory.Equivalence
/-! SOURCE ONLY. Pure categorical cancellation, isolated from any ring/sheaf
presentation. The comparison is the existing natural Iso; no triangle premise
is supplied because it is the actual equivalence triangle. -/
namespace Iut.SourceFaithful.TwistComparisonTriangle
open CategoryTheory
universe u₁ u₂ v₁ v₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

theorem cancel (P : C ⥤ D) (T : D ⥤ D) (e : C ≌ C)
    (α : e.functor ⋙ P ≅ P ⋙ T) (M : C) :
    T.map (P.map (e.unit.app M)) ≫
      α.inv.app (e.inverse.obj (e.functor.obj M)) ≫
      P.map (e.counit.app (e.functor.obj M)) = α.inv.app M := by
  let η : M ⟶ e.inverse.obj (e.functor.obj M) := e.unit.app M
  let ε : e.functor.obj (e.inverse.obj (e.functor.obj M)) ⟶ e.functor.obj M :=
    e.counit.app (e.functor.obj M)
  let β (X : C) : T.obj (P.obj X) ⟶ P.obj (e.functor.obj X) := α.inv.app X
  change T.map (P.map η) ≫ β (e.inverse.obj (e.functor.obj M)) ≫ P.map ε = β M
  have hn : T.map (P.map η) ≫ β (e.inverse.obj (e.functor.obj M)) =
      β M ≫ P.map (e.functor.map η) := α.inv.naturality η
  have ht : e.functor.map η ≫ ε = 𝟙 (e.functor.obj M) := e.functor_unitIso_comp M
  calc
    _ = (β M ≫ P.map (e.functor.map η)) ≫ P.map ε := by
      simpa only [Category.assoc] using congrArg (fun k ↦ k ≫ P.map ε) hn
    _ = β M := by
      rw [Category.assoc, ← P.map_comp, ht, P.map_id, Category.comp_id]

end Iut.SourceFaithful.TwistComparisonTriangle
#print axioms Iut.SourceFaithful.TwistComparisonTriangle.cancel
