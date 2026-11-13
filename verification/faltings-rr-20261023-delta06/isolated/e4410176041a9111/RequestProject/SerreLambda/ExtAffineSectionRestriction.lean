module

public import RequestProject.SerreLambda.ExtAffineChartRestriction

/-! The actual affine pullback unit, under the canonical chart comparisons, induces precisely the original presheaf restriction. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical
universe u
variable {Y : Scheme.{u}} (M : Y.Modules)

/-- The actual restriction construction, as a categorical equality before
any evaluation or comparison of concrete element coercions. -/
theorem affineSpecSectionRestriction_forget {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map
        (affineSpecSectionRestriction M hU hV h) =
      M.presheaf.map (homOfLE (show hV.fromSpec ''ᵁ ⊤ ≤ hU.fromSpec ''ᵁ ⊤ by
        simpa using h)).op := by
  letI := affineSpecRestriction_isOpenImmersion hU hV h
  dsimp only [affineSpecSectionRestriction]
  rw [Functor.map_comp, affinePushforwardSection_forget, affineSectionFunctor_map_forget]
  erw [Category.comp_id]
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app]
  change ((Scheme.Modules.restrictAdjunction
        (Spec.map (Y.presheaf.map (homOfLE h).op))).unit.app (M.restrict hU.fromSpec)).app ⊤ ≫
    (affineSpecRestrictionIso M hU hV h).hom.app ⊤ = _
  rw [Scheme.Modules.restrictAdjunction_unit_app_app, affineSpecRestrictionIso_hom_app,
    Scheme.Modules.restrict_map, ← M.presheaf.map_comp]
  congr 1



/-- Evaluation of the actual geometric restriction construction uses
precisely the induced inclusion of the two affine-chart images. -/
theorem affineSpecSectionRestriction_apply {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (x : Γ(M.restrict hU.fromSpec, ⊤)) :
    affineSpecSectionRestriction M hU hV h x =
      M.presheaf.map (homOfLE (show hV.fromSpec ''ᵁ ⊤ ≤ hU.fromSpec ''ᵁ ⊤ by
        simpa using h)).op x :=
  ConcreteCategory.congr_hom (affineSpecSectionRestriction_forget M hU hV h) x



/-- The induced map on sections is precisely the original presheaf map. -/
theorem affineSpecSectionRestriction_sections {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    affineSpecSectionRestriction M hU hV h ≫
      (ModuleCat.restrictScalars (Y.presheaf.map (homOfLE h).op).hom).map
        (affineSpecSectionsIso M V hV).hom =
      (affineSpecSectionsIso M U hU).hom ≫ actualSectionRestriction M h := by
  apply (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map_injective
  change (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map
      (affineSpecSectionRestriction M hU hV h) ≫
      (forget₂ (ModuleCat Γ(Y, V)) AddCommGrpCat).map (affineSpecSectionsIso M V hV).hom =
    (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map (affineSpecSectionsIso M U hU).hom ≫
      M.presheaf.map (homOfLE h).op
  rw [affineSpecSectionRestriction_forget, affineSpecSectionsIso_forget,
    affineSpecSectionsIso_forget, ← M.presheaf.map_comp, ← M.presheaf.map_comp]
  congr 1



/-- The actual pullback unit, followed by the canonical chart comparison,
is the restriction unit followed by the canonical restriction comparison. -/
theorem affineSpecPullbackUnit_eq {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    letI := affineSpecRestriction_isOpenImmersion hU hV h
    (Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (Y.presheaf.map (homOfLE h).op))).unit.app (M.restrict hU.fromSpec) ≫
      (Scheme.Modules.pushforward (Spec.map (Y.presheaf.map (homOfLE h).op))).map
        (affineSpecPullbackRestrictionIso M hU hV h).hom =
    (Scheme.Modules.restrictAdjunction
        (Spec.map (Y.presheaf.map (homOfLE h).op))).unit.app (M.restrict hU.fromSpec) ≫
      (Scheme.Modules.pushforward (Spec.map (Y.presheaf.map (homOfLE h).op))).map
        (affineSpecRestrictionIso M hU hV h).hom := by
  letI := affineSpecRestriction_isOpenImmersion hU hV h
  rw [← pullbackUnit_restrict]
  simp [affineSpecPullbackRestrictionIso, Functor.map_comp, Category.assoc]



/-- The exact geometric-unit square on the actual affine section modules.
This is the concrete two-chart consumer for the ideal/conormal comparison. -/
theorem affineSpecPullbackUnit_sections {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    (moduleSpecΓFunctor (R := Γ(Y, U))).map
      ((Scheme.Modules.pullbackPushforwardAdjunction
          (Spec.map (Y.presheaf.map (homOfLE h).op))).unit.app (M.restrict hU.fromSpec) ≫
        (Scheme.Modules.pushforward (Spec.map (Y.presheaf.map (homOfLE h).op))).map
          (affineSpecPullbackRestrictionIso M hU hV h).hom) ≫
      (affinePushforwardSectionsNatIso (Y.presheaf.map (homOfLE h).op)).hom.app
        (M.restrict hV.fromSpec) ≫
      (ModuleCat.restrictScalars (Y.presheaf.map (homOfLE h).op).hom).map
        (affineSpecSectionsIso M V hV).hom =
      (affineSpecSectionsIso M U hU).hom ≫ actualSectionRestriction M h := by
  letI := affineSpecRestriction_isOpenImmersion hU hV h
  exact (congrArg
    (fun k : M.restrict hU.fromSpec ⟶
        (Scheme.Modules.pushforward (Spec.map (Y.presheaf.map (homOfLE h).op))).obj
          (M.restrict hV.fromSpec) =>
      (moduleSpecΓFunctor (R := Γ(Y, U))).map k ≫
        (affinePushforwardSectionsNatIso (Y.presheaf.map (homOfLE h).op)).hom.app
          (M.restrict hV.fromSpec) ≫
        (ModuleCat.restrictScalars (Y.presheaf.map (homOfLE h).op).hom).map
          (affineSpecSectionsIso M V hV).hom)
    (affineSpecPullbackUnit_eq M hU hV h)).trans (by
      simpa only [affineSpecSectionRestriction, Category.assoc] using
        affineSpecSectionRestriction_sections M hU hV h)



end ArithCoh.SerreLambda
