import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackSections

/-! Outer projection of the four independently defined section comparisons. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange
universe u

theorem affineOpenPullbackSectionsIso_hom {X Y : Scheme.{u}}
    (f : X ⟶ Y) (N : Y.Modules) (U : Y.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))
    [(N.restrict hU.fromSpec).IsQuasicoherent] :
    (affineOpenPullbackSectionsIso f N U hU hV).hom =
      (ModuleCat.extendScalars (f.app U).hom).map (affineOpenSectionsIso N U hU).inv ≫
        (affinePullbackSectionsIso (f.app U) (N.restrict hU.fromSpec)).hom ≫
        (moduleSpecΓFunctor (R := Γ(X, f ⁻¹ᵁ U))).map
          (affineOpenPullbackRestrictionIso f N U hU hV).inv ≫
        (affineOpenSectionsIso ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U) hV).hom := by
  simp only [affineOpenPullbackSectionsIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]

end ArithCoh.Archimedean.H1BaseChange
