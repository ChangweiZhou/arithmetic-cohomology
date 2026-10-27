import Mathlib.CategoryTheory.Adjunction.Basic
/-! SOURCE ONLY. Exact unit formula for composition followed by the SAME
right-adjoint transport. No Oka objects or expanded equivalence units. -/
namespace Iut.SourceFaithful.AdjunctionUnitTransport
open CategoryTheory
universe u₁ u₂ u₃ v₁ v₂ v₃
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

theorem comp_transport_unit {L : C ⥤ D} {P : D ⥤ C}
    {S : D ⥤ E} {V : E ⥤ D} {Q : E ⥤ C}
    (a : L ⊣ P) (b : S ⊣ V) (R : V ⋙ P ≅ Q) (M : C) :
    ((a.comp b).ofNatIsoRight R).unit.app M =
      a.unit.app M ≫ P.map (b.unit.app (L.obj M)) ≫ R.hom.app (S.obj (L.obj M)) := by
  change (a.comp b).unit.app M ≫ R.hom.app (S.obj (L.obj M)) = _
  exact (congrArg (fun k ↦ k ≫ R.hom.app (S.obj (L.obj M)))
    (a.comp_unit_app b M)).trans
      (Category.assoc (a.unit.app M) (P.map (b.unit.app (L.obj M)))
        (R.hom.app (S.obj (L.obj M))))
end Iut.SourceFaithful.AdjunctionUnitTransport
#print axioms Iut.SourceFaithful.AdjunctionUnitTransport.comp_transport_unit
