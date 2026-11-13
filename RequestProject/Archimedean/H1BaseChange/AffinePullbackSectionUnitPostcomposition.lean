import RequestProject.Archimedean.H1BaseChange.AffinePullbackSectionGeneratorNaturality
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange
universe u
variable {B A : CommRingCat.{u}} (φ : B ⟶ A)
  (N : (Spec B).Modules) [N.IsQuasicoherent]
  (M : ModuleCat.{u} B) (g : M ⟶ (moduleSpecΓFunctor (R := B)).obj N)
  (P : ModuleCat.{u} A)
  (k : (moduleSpecΓFunctor (R := A)).obj ((Scheme.Modules.pullback (Spec.map φ)).obj N) ⟶ P)

/-- Postcomposition of the actual affine sections comparison stays in ModuleCat. -/
theorem affinePullbackSectionsIso_map_unit_postcomp :
    (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M ≫
      (ModuleCat.restrictScalars φ.hom).map
        ((ModuleCat.extendScalars φ.hom).map g ≫ (affinePullbackSectionsIso φ N).hom ≫ k) =
      g ≫ affinePullbackSectionsUnit φ N ≫ (ModuleCat.restrictScalars φ.hom).map k := by
  have H := congrArg
    (fun t : M ⟶ (ModuleCat.restrictScalars φ.hom).obj
        ((moduleSpecΓFunctor (R := A)).obj ((Scheme.Modules.pullback (Spec.map φ)).obj N)) =>
      t ≫ (ModuleCat.restrictScalars φ.hom).map k)
    (affinePullbackSectionsIso_map_unit φ N M g)
  simpa only [Functor.map_comp, Category.assoc] using H

end ArithCoh.Archimedean.H1BaseChange
