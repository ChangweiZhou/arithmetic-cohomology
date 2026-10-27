import Oka.Geometry.RingedSpace.LocallyRingedSpace.ModulesComp
import Iut.SourceFaithful.Algebra.AdjunctionCompositeMates
import Iut.SourceFaithful.Algebra.TwistCoefficientComposition
/-! SOURCE ONLY. The actual LRS pullback-composition comparison computes the
same mate as the original pushforward-composition transport. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.PullbackCompositeMates
open TwistCoefficientComposition
variable {X Y Z : LocallyRingedSpace.{u}}

theorem actual_comp_adjoint (f : Y ⟶ X) (g : Z ⟶ Y) (t : Z ⟶ X) (ht : g ≫ f = t)
    (A : SheafOfModules.{u} X.ringSheaf) (B : SheafOfModules.{u} Y.ringSheaf)
    (C : SheafOfModules.{u} Z.ringSheaf) (a : f.pullbackModules.obj A ⟶ B)
    (b : g.pullbackModules.obj B ⟶ C) :
    t.pullbackModulesAdj.homEquiv A C
      (((Hom.pullbackModulesCongr ht.symm).app A).hom ≫
        ((Hom.pullbackModulesComp g f).app A).inv ≫ g.pullbackModules.map a ≫ b) =
      f.pullbackModulesAdj.homEquiv A B a ≫
        (SheafOfModules.pushforward f.toRingSheafHom).map (g.pullbackModulesAdj.homEquiv B C b) ≫
        (SheafOfModules.pushforwardComp f.toRingSheafHom g.toRingSheafHom).hom.app C ≫
          (pushforwardCongr ht).hom.app C := by
  cases ht
  have h₁ := AdjunctionCompositeMates.compIso_inv_adjoint
    f.pullbackModulesAdj g.pullbackModulesAdj (g ≫ f).pullbackModulesAdj
    (SheafOfModules.pushforwardComp f.toRingSheafHom g.toRingSheafHom) A C
    (g.pullbackModules.map a ≫ b)
  have h₂ := AdjunctionCompositeMates.comp_homEquiv_maps
    f.pullbackModulesAdj g.pullbackModulesAdj a b
  have h := h₁.trans (congrArg (fun z ↦ z ≫
    (SheafOfModules.pushforwardComp f.toRingSheafHom g.toRingSheafHom).hom.app C) h₂)
  let κ := Adjunction.leftAdjointCompIso f.pullbackModulesAdj g.pullbackModulesAdj
    (g ≫ f).pullbackModulesAdj (SheafOfModules.pushforwardComp f.toRingSheafHom g.toRingSheafHom)
  let δ := ((Hom.pullbackModulesCongr (rfl : g ≫ f = g ≫ f)).app A).hom
  let γ := ((Hom.pullbackModulesComp g f).app A).inv
  let q := (SheafOfModules.pushforwardComp f.toRingSheafHom g.toRingSheafHom).hom.app C
  let α := f.pullbackModulesAdj.homEquiv A B a
  let β := (SheafOfModules.pushforward f.toRingSheafHom).map
    (g.pullbackModulesAdj.homEquiv B C b)
  let ε := (pushforwardCongr (rfl : g ≫ f = g ≫ f)).hom.app C
  have hδ : δ = 𝟙 ((g ≫ f).pullbackModules.obj A) := rfl
  have hγ : γ = κ.inv.app A := rfl
  have hε : ε = 𝟙 ((SheafOfModules.pushforward (g ≫ f).toRingSheafHom).obj C) := rfl
  have hleftMap : δ ≫ γ ≫ g.pullbackModules.map a ≫ b =
      κ.inv.app A ≫ g.pullbackModules.map a ≫ b :=
    (congrArg (fun z ↦ z ≫ γ ≫ g.pullbackModules.map a ≫ b) hδ).trans
      ((Category.id_comp (γ ≫ g.pullbackModules.map a ≫ b)).trans
        (congrArg (fun z ↦ z ≫ g.pullbackModules.map a ≫ b) hγ))
  have hleft := congrArg (fun z ↦ (g ≫ f).pullbackModulesAdj.homEquiv A C z) hleftMap
  have hrightDrop : α ≫ β ≫ q ≫ ε = α ≫ β ≫ q :=
    (congrArg (fun z ↦ α ≫ β ≫ q ≫ z) hε).trans
      (congrArg (fun z ↦ α ≫ β ≫ z) (Category.comp_id q))
  have hright : (α ≫ β) ≫ q = α ≫ β ≫ q ≫ ε :=
    (Category.assoc α β q).trans hrightDrop.symm
  exact hleft.trans (h.trans hright)

end Iut.SourceFaithful.PullbackCompositeMates
#print axioms Iut.SourceFaithful.PullbackCompositeMates.actual_comp_adjoint
