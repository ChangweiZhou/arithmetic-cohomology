import RequestProject.Archimedean.H1BaseChange.AffinePullbackSections
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.Archimedean.H1BaseChange
universe u
variable {B A : CommRingCat.{u}} (φ : B ⟶ A)
  (N : (Spec B).Modules) [N.IsQuasicoherent]
  (M : ModuleCat.{u} B) (g : M ⟶ (moduleSpecΓFunctor (R := B)).obj N)

theorem affinePullbackSectionsIso_map_unit :
    (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M ≫
      (ModuleCat.restrictScalars φ.hom).map
        ((ModuleCat.extendScalars φ.hom).map g ≫ (affinePullbackSectionsIso φ N).hom) =
      g ≫ affinePullbackSectionsUnit φ N := by
  have hn := (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.naturality g
  simp only [Functor.id_map, Functor.comp_map] at hn
  calc
    _ = ((ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M ≫
        (ModuleCat.restrictScalars φ.hom).map ((ModuleCat.extendScalars φ.hom).map g)) ≫
        (ModuleCat.restrictScalars φ.hom).map (affinePullbackSectionsIso φ N).hom := by
      rw [Functor.map_comp, Category.assoc]
    _ = (g ≫ (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app
        ((moduleSpecΓFunctor (R := B)).obj N)) ≫
        (ModuleCat.restrictScalars φ.hom).map (affinePullbackSectionsIso φ N).hom :=
      congrArg (fun k => k ≫
        (ModuleCat.restrictScalars φ.hom).map (affinePullbackSectionsIso φ N).hom) hn.symm
    _ = _ := by rw [Category.assoc, affinePullbackSectionsIso_unit]

/-- Evaluate the scalar-extension unit before constructing an intermediate section tensor. -/
theorem affinePullbackSectionsIso_map_one_tmul (s : M) :
    (affinePullbackSectionsIso φ N).hom
      ((ModuleCat.extendScalars φ.hom).map g ((1 : A) ⊗ₜ[B,φ.hom] s)) =
      affinePullbackSectionsUnit φ N (g s) :=
  congrArg (fun k => k s) (affinePullbackSectionsIso_map_unit φ N M g)

end ArithCoh.Archimedean.H1BaseChange
