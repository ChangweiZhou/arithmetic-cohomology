import RequestProject.Archimedean.ThetaFamily.PullbackUnitComposition

noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean.ThetaFamily
variable {W X Y Z : Scheme.{0}}

/-- Component form of the established sheaf pullback associativity. -/
theorem pullbackComposition_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (M : Z.Modules) :
    (Scheme.Modules.pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj M) ≫
      (Scheme.Modules.pullbackComp (f ≫ g) h).hom.app M =
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g h).hom.app M) ≫
      (Scheme.Modules.pullbackComp f (g ≫ h)).hom.app M := by
  exact congrArg (fun e => e.hom.app M)
    (SheafOfModules.pullback_assoc h.toRingCatSheafHom g.toRingCatSheafHom
      f.toRingCatSheafHom)

/-- Component form of the established left identity comparison. -/
theorem pullbackComposition_id_right (f : X ⟶ Y) (M : Y.Modules) :
    (Scheme.Modules.pullbackComp f (𝟙 Y)).hom.app M =
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackId Y).hom.app M) := by
  exact congrArg (fun e => e.hom.app M)
    (SheafOfModules.pullback_id_comp f.toRingCatSheafHom)

/-- Component form of the established right identity comparison. -/
theorem pullbackComposition_id_left (f : X ⟶ Y) (M : Y.Modules) :
    (Scheme.Modules.pullbackComp (𝟙 X) f).hom.app M =
      (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback f).obj M) := by
  exact congrArg (fun e => e.hom.app M)
    (SheafOfModules.pullback_comp_id f.toRingCatSheafHom)

end ArithCoh.Archimedean.ThetaFamily
