import Mathlib.CategoryTheory.Adjunction.Unique
import Iut.SourceFaithful.Algebra.AdjunctionUnitTransport
import Iut.SourceFaithful.Algebra.TwistComparisonTriangle
/-! SOURCE ONLY. Pure mates coherence. The abstract counit-square premise is
instantiated by the independently CHECKED actual twist/pushforward square;
it is not a premise of the source frame theorem or any Gate A target. -/
namespace Iut.SourceFaithful.AdjunctionTwistMates
open CategoryTheory
universe u₁ u₂ v₁ v₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (P : D ⥤ C) (e : C ≌ C) (d : D ≌ D)
  (φ : d.functor ⋙ P ≅ P ⋙ e.functor)
  (ρ : d.inverse ⋙ P ≅ P ⋙ e.inverse)
  (hS : ∀ N : D, e.counit.app (P.obj N) =
    e.functor.map (ρ.inv.app N) ≫ φ.inv.app (d.inverse.obj N) ≫ P.map (d.counit.app N))

include hS in
/-- Exact cancellation of the transported right comparison, followed by the
already checked equivalence triangle. All maps below have fixed typed endpoints. -/
private theorem cancel_transport {X : C} (M : D) (k : X ⟶ P.obj M) :
    e.functor.map (k ≫ P.map (d.unit.app M) ≫ ρ.hom.app (d.functor.obj M)) ≫
      e.counit.app (P.obj (d.functor.obj M)) =
        e.functor.map k ≫ φ.inv.app M := by
  let η : M ⟶ d.inverse.obj (d.functor.obj M) := d.unit.app M
  let ε : d.functor.obj (d.inverse.obj (d.functor.obj M)) ⟶ d.functor.obj M :=
    d.counit.app (d.functor.obj M)
  let r : P.obj (d.inverse.obj (d.functor.obj M)) ⟶
      e.inverse.obj (P.obj (d.functor.obj M)) := ρ.hom.app (d.functor.obj M)
  let ri : e.inverse.obj (P.obj (d.functor.obj M)) ⟶
      P.obj (d.inverse.obj (d.functor.obj M)) := ρ.inv.app (d.functor.obj M)
  let β (Z : D) : e.functor.obj (P.obj Z) ⟶ P.obj (d.functor.obj Z) := φ.inv.app Z
  let c : e.functor.obj (e.inverse.obj (P.obj (d.functor.obj M))) ⟶
      P.obj (d.functor.obj M) := e.counit.app (P.obj (d.functor.obj M))
  have hc : c = e.functor.map ri ≫ β (d.inverse.obj (d.functor.obj M)) ≫ P.map ε :=
    hS (d.functor.obj M)
  have hr : r ≫ ri = 𝟙 _ := ρ.hom_inv_id_app (d.functor.obj M)
  have ht : e.functor.map (P.map η) ≫ β (d.inverse.obj (d.functor.obj M)) ≫
      P.map ε = β M := TwistComparisonTriangle.cancel P e.functor d φ M
  change e.functor.map (k ≫ P.map η ≫ r) ≫ c = e.functor.map k ≫ β M
  calc
    _ = e.functor.map k ≫ e.functor.map (P.map η) ≫ e.functor.map r ≫
        e.functor.map ri ≫ β (d.inverse.obj (d.functor.obj M)) ≫ P.map ε := by
      rw [hc, e.functor.map_comp, e.functor.map_comp]
      simp only [Category.assoc]
    _ = e.functor.map k ≫ (e.functor.map (P.map η) ≫
        β (d.inverse.obj (d.functor.obj M)) ≫ P.map ε) := by
      rw [← e.functor.map_comp_assoc r ri, hr, e.functor.map_id, Category.id_comp]
    _ = e.functor.map k ≫ β M := congrArg (fun z ↦ e.functor.map k ≫ z) ht

variable {L : C ⥤ D} (a : L ⊣ P)

include hS in
/-- Coherence of the exact leftAdjointUniq comparison with the original hom-set
mate. The only square input is the supported abstract counit identity above. -/
theorem homEquiv_comparison (M : C) (N : D) (g : L.obj M ⟶ N) :
    a.homEquiv (e.functor.obj M) (d.functor.obj N)
      (((e.toAdjunction.comp a).leftAdjointUniq
          ((a.comp d.toAdjunction).ofNatIsoRight ρ)).hom.app M ≫ d.functor.map g) =
      e.functor.map (a.homEquiv M N g) ≫ φ.inv.app N := by
  let a₁ := e.toAdjunction.comp a
  let a₂ := (a.comp d.toAdjunction).ofNatIsoRight ρ
  let B : L.obj (e.functor.obj M) ⟶ d.functor.obj (L.obj M) :=
    (a₁.leftAdjointUniq a₂).hom.app M
  let η : M ⟶ P.obj (L.obj M) := a.unit.app M
  let η₂ : M ⟶ e.inverse.obj (P.obj (d.functor.obj (L.obj M))) := a₂.unit.app M
  let b : e.functor.obj M ⟶ P.obj (d.functor.obj (L.obj M)) :=
    a.homEquiv _ _ B
  have hbase := Adjunction.homEquiv_leftAdjointUniq_hom_app a₁ a₂ M
  have hb : e.toAdjunction.homEquiv M (P.obj (d.functor.obj (L.obj M))) b = η₂ := by
    dsimp only [a₁] at hbase
    simp only [Adjunction.comp_homEquiv, Equiv.trans_apply] at hbase
    exact hbase
  have hbf : b = e.functor.map η₂ ≫ e.counit.app (P.obj (d.functor.obj (L.obj M))) :=
    (e.toAdjunction.homEquiv _ _).eq_symm_apply.mpr hb
  have hu : η₂ = η ≫ P.map (d.unit.app (L.obj M)) ≫
      ρ.hom.app (d.functor.obj (L.obj M)) :=
    AdjunctionUnitTransport.comp_transport_unit a d.toAdjunction ρ M
  have hmap := congrArg (fun z ↦ e.functor.map z ≫
    e.counit.app (P.obj (d.functor.obj (L.obj M)))) hu
  have hbc : b = e.functor.map η ≫ φ.inv.app (L.obj M) :=
    hbf.trans (hmap.trans (cancel_transport P e d φ ρ hS (L.obj M) η))
  let β (Z : D) : e.functor.obj (P.obj Z) ⟶ P.obj (d.functor.obj Z) := φ.inv.app Z
  have hn : e.functor.map (P.map g) ≫ β N = β (L.obj M) ≫ P.map (d.functor.map g) :=
    φ.inv.naturality g
  change a.homEquiv _ _ (B ≫ d.functor.map g) = _
  calc
    _ = b ≫ P.map (d.functor.map g) := a.homEquiv_naturality_right B (d.functor.map g)
    _ = (e.functor.map η ≫ β (L.obj M)) ≫ P.map (d.functor.map g) :=
      congrArg (fun z ↦ z ≫ P.map (d.functor.map g)) hbc
    _ = e.functor.map η ≫ (e.functor.map (P.map g) ≫ β N) :=
      (Category.assoc _ _ _).trans (congrArg (fun z ↦ e.functor.map η ≫ z) hn.symm)
    _ = e.functor.map (η ≫ P.map g) ≫ β N :=
      (e.functor.map_comp_assoc η (P.map g) (β N)).symm
    _ = e.functor.map (a.homEquiv M N g) ≫ φ.inv.app N := rfl
end Iut.SourceFaithful.AdjunctionTwistMates
#print axioms Iut.SourceFaithful.AdjunctionTwistMates.homEquiv_comparison
