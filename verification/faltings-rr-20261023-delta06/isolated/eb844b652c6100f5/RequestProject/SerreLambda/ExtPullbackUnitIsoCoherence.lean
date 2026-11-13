module

public import RequestProject.RelativeCanonical.PullbackUnit
public import RequestProject.SerreLambda.PullbackUnitCoherence
public import RequestProject.SerreLambda.ExtAtlasSourceRestrictionCore

/-! Canonical structure-module comparisons respect actual pullback transport. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

section Composition
variable {P Q S : Scheme.{0}} (f : P ⟶ Q) (g : Q ⟶ S)

private theorem pullbackUnitIso_homEquiv {X Y : Scheme.{0}} (m : X ⟶ Y) :
    (Scheme.Modules.pullbackPushforwardAdjunction m).homEquiv _ _
      (pullbackUnitIso m).hom =
        SheafOfModules.unitToPushforwardObjUnit m.toRingCatSheafHom :=
  SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _

/-- The inverse composition comparison preserves the canonical structure-module map. -/
theorem pullbackUnitIso_comp_inv :
    (Scheme.Modules.pullbackComp f g).inv.app (SheafOfModules.unit S.ringCatSheaf) ≫
      (Scheme.Modules.pullback f).map (pullbackUnitIso g).hom ≫
        (pullbackUnitIso f).hom = (pullbackUnitIso (f ≫ g)).hom := by
  let M := SheafOfModules.unit S.ringCatSheaf
  let N := SheafOfModules.unit P.ringCatSheaf
  let t : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ⟶ N :=
    (Scheme.Modules.pullback f).map (pullbackUnitIso g).hom ≫ (pullbackUnitIso f).hom
  let adj := (Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f)
  have ht : adj.homEquiv _ _ t =
      SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward g).map
          (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
    dsimp only [adj, t]
    rw [Adjunction.comp_homEquiv]
    change (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M
        ((Scheme.Modules.pushforward f).obj N)
        ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
          ((Scheme.Modules.pullback g).obj M) N
          ((Scheme.Modules.pullback f).map (pullbackUnitIso g).hom ≫
            (pullbackUnitIso f).hom)) = _
    rw [Adjunction.homEquiv_naturality_left, pullbackUnitIso_homEquiv,
      Adjunction.homEquiv_naturality_right, pullbackUnitIso_homEquiv]
  have hp : (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward g).map
        (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app N =
        SheafOfModules.unitToPushforwardObjUnit (f ≫ g).toRingCatSheafHom := by
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    rfl
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _).injective
  change (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _
      ((Scheme.Modules.pullbackComp f g).inv.app M ≫ t) = _
  calc
    _ = ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app M ≫
        (Scheme.Modules.pushforward (f ≫ g)).map
          ((Scheme.Modules.pullbackComp f g).inv.app M)) ≫
        (Scheme.Modules.pushforward (f ≫ g)).map t := by
      rw [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
    _ = (adj.unit.app M ≫ (Scheme.Modules.pushforwardComp f g).hom.app _) ≫
        (Scheme.Modules.pushforward (f ≫ g)).map t := by
      rw [← pullbackUnit_comp_inv f g M]
      rfl
    _ = adj.homEquiv _ _ t ≫ (Scheme.Modules.pushforwardComp f g).hom.app N := by
      rw [Adjunction.homEquiv_unit, Category.assoc, Category.assoc]
      exact congrArg (fun z => adj.unit.app M ≫ z)
        ((Scheme.Modules.pushforwardComp f g).hom.naturality t).symm
    _ = _ := by rw [ht, hp, pullbackUnitIso_homEquiv]

/-- The actual pullback composition isomorphism preserves the canonical unit isomorphisms. -/
theorem pullbackUnitIso_comp :
    (Scheme.Modules.pullbackComp f g).hom.app (SheafOfModules.unit S.ringCatSheaf) ≫
      (pullbackUnitIso (f ≫ g)).hom =
    (Scheme.Modules.pullback f).map (pullbackUnitIso g).hom ≫ (pullbackUnitIso f).hom := by
  rw [← pullbackUnitIso_comp_inv f g]
  simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]

end Composition

/-- Equality transport preserves the canonical unit map. -/
theorem pullbackUnitIso_congr {P Q : Scheme.{0}} {f g : P ⟶ Q} (h : f = g) :
    (Scheme.Modules.pullbackCongr h).hom.app (SheafOfModules.unit Q.ringCatSheaf) ≫
      (pullbackUnitIso g).hom = (pullbackUnitIso f).hom := by
  subst g
  simp [Scheme.Modules.pullbackCongr]

/-- The canonical source-square transport preserves the actual structure-module frames. -/
theorem actualSourceSquareIso_unit {P Q R S : Scheme.{0}}
    (f : P ⟶ Q) (g : Q ⟶ S) (a : P ⟶ R) (k : R ⟶ S)
    (h : f ≫ g = a ≫ k) :
    (actualSourceSquareIso f g a k h).hom.app (SheafOfModules.unit S.ringCatSheaf) ≫
      (Scheme.Modules.pullback a).map (pullbackUnitIso k).hom ≫
        (pullbackUnitIso a).hom =
    (Scheme.Modules.pullback f).map (pullbackUnitIso g).hom ≫ (pullbackUnitIso f).hom := by
  simp only [actualSourceSquareIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Category.assoc]
  rw [pullbackUnitIso_comp_inv, pullbackUnitIso_congr, pullbackUnitIso_comp]

end ArithCoh.SerreLambda
