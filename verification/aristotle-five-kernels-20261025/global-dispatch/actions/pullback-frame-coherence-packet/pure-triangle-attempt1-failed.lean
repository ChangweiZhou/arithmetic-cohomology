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
  have hn := α.inv.naturality (e.unit.app M)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hn
  have ht : e.functor.map (e.unit.app M) ≫ e.counit.app (e.functor.obj M) =
      𝟙 (e.functor.obj M) := e.functor_unitIso_comp M
  calc
    _ = (α.inv.app M ≫ P.map (e.functor.map (e.unit.app M))) ≫
        P.map (e.counit.app (e.functor.obj M)) := by
      simpa only [Category.assoc] using
        congrArg (fun k ↦ k ≫ P.map (e.counit.app (e.functor.obj M))) hn
    _ = α.inv.app M := by
      rw [Category.assoc, ← P.map_comp, ht, P.map_id, Category.comp_id]
end Iut.SourceFaithful.TwistComparisonTriangle
#print axioms Iut.SourceFaithful.TwistComparisonTriangle.cancel
