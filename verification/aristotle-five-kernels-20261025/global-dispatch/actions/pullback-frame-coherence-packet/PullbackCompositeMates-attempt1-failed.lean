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
  simpa only [Hom.pullbackModulesCongr, Hom.pullbackModulesComp,
    SheafOfModules.pullbackComp, pushforwardCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp, Category.comp_id, Category.assoc] using h
end Iut.SourceFaithful.PullbackCompositeMates
#print axioms Iut.SourceFaithful.PullbackCompositeMates.actual_comp_adjoint
