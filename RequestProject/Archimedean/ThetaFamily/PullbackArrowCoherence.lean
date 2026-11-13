import RequestProject.Archimedean.ThetaFamily.PullbackCompositionCoherence

noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean.ThetaFamily
variable {W X Y Z : Scheme.{0}}

@[reassoc] theorem pullbackCongr_trans {f g h : X ⟶ Y}
    (e : f = g) (e' : g = h) (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr e).hom.app M ≫
      (Scheme.Modules.pullbackCongr e').hom.app M =
    (Scheme.Modules.pullbackCongr (e.trans e')).hom.app M := by
  subst g; subst h
  simp [Scheme.Modules.pullbackCongr]

@[reassoc] theorem pullbackComposition_congr_left {f f' : X ⟶ Y}
    (e : f = f') (g : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackCongr e).hom.app ((Scheme.Modules.pullback g).obj M) ≫
      (Scheme.Modules.pullbackComp f' g).hom.app M =
    (Scheme.Modules.pullbackComp f g).hom.app M ≫
      (Scheme.Modules.pullbackCongr (congrArg (fun k => k ≫ g) e)).hom.app M := by
  subst f'
  simp [Scheme.Modules.pullbackCongr]

@[reassoc] theorem pullbackComposition_congr_right (f : X ⟶ Y)
    {g g' : Y ⟶ Z} (e : g = g') (M : Z.Modules) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackCongr e).hom.app M) ≫
      (Scheme.Modules.pullbackComp f g').hom.app M =
    (Scheme.Modules.pullbackComp f g).hom.app M ≫
      (Scheme.Modules.pullbackCongr (congrArg (fun k => f ≫ k) e)).hom.app M := by
  subst g'
  simp [Scheme.Modules.pullbackCongr]

@[reassoc] theorem pullbackComposition_assoc_inv (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackComp (f ≫ g) h).hom.app M =
      (Scheme.Modules.pullbackComp f g).inv.app ((Scheme.Modules.pullback h).obj M) ≫
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g h).hom.app M) ≫
      (Scheme.Modules.pullbackComp f (g ≫ h)).hom.app M := by
  apply (cancel_epi ((Scheme.Modules.pullbackComp f g).hom.app
    ((Scheme.Modules.pullback h).obj M))).mp
  simpa only [Iso.hom_inv_id_app_assoc, Category.assoc] using
    pullbackComposition_assoc f g h M

/-- The canonical unit-sheaf pullback comparison agrees with identity pullback. -/
theorem pullbackUnit_identity (X : Scheme.{0}) :
    (pullbackUnitIso (𝟙 X)).hom =
      (Scheme.Modules.pullbackId X).hom.app (SheafOfModules.unit X.ringCatSheaf) := by
  let U := SheafOfModules.unit X.ringCatSheaf
  apply (cancel_epi ((Scheme.Modules.pullback (𝟙 X)).map
    (pullbackUnitIso (𝟙 X)).hom)).mp
  rw [← originalPullbackUnitIso_comp]
  rw [pullbackComposition_id_left]
  exact ((Scheme.Modules.pullbackId X).hom.naturality
    (pullbackUnitIso (𝟙 X)).hom).symm

end ArithCoh.Archimedean.ThetaFamily
