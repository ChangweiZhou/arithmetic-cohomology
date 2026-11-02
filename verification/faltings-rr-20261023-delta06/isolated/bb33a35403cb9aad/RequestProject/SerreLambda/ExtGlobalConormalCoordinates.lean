module

public import RequestProject.SerreLambda.ExtGlobalConormalRestriction
public import RequestProject.SerreLambda.ExtAffineSectionRestriction

/-! The actual affine-chart pullback unit in the original section coordinates.
This is the source-chart input for evaluating the global conormal class map. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda

universe u
variable {Y : Scheme.{u}} (M : Y.Modules) (U : Y.Opens) (hU : IsAffineOpen U)

/-- The inverse affine section comparison is the opposite equality transport. -/
theorem affineSpecSectionsIso_inv_forget :
    (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map (affineSpecSectionsIso M U hU).inv =
      M.presheaf.map (eqToHom (show hU.fromSpec ''ᵁ ⊤ = U by simp)).op := by
  let F := forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat
  let e := affineSpecSectionsIso M U hU
  apply (cancel_mono (F.map e.hom)).mp
  rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [affineSpecSectionsIso_forget, ← M.presheaf.map_comp]
  symm
  exact (congrArg M.presheaf.map (Subsingleton.elim _ (𝟙 _))).trans
    (M.presheaf.map_id _)

/-- The genuine geometric pullback unit, evaluated on the original affine
open, agrees with the existing affine section and restriction comparisons. -/
theorem affinePullbackUnit_originalSections :
    ((Scheme.Modules.pullbackPushforwardAdjunction hU.fromSpec).unit.app M).app U ≫
      ((Scheme.Modules.pullback hU.fromSpec).obj M).presheaf.map
        (eqToHom hU.fromSpec_preimage_self.symm).op =
      (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map
          (affineSpecSectionsIso M U hU).inv ≫
        ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).hom.app M).app ⊤ := by
  let g := hU.fromSpec
  let e := (Scheme.Modules.restrictFunctorIsoPullback g).app M
  have hu := congrArg (fun k : M ⟶ (Scheme.Modules.pushforward g).obj
      ((Scheme.Modules.pullback g).obj M) => k.app U)
    (pullbackUnit_restrict g M)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at hu
  rw [← hu, Category.assoc]
  have hn := e.hom.mapPresheaf.naturality
    (eqToHom hU.fromSpec_preimage_self.symm).op
  change (M.restrict g).presheaf.map
      (eqToHom hU.fromSpec_preimage_self.symm).op ≫ e.hom.app ⊤ =
    e.hom.app (g ⁻¹ᵁ U) ≫ ((Scheme.Modules.pullback g).obj M).presheaf.map
      (eqToHom hU.fromSpec_preimage_self.symm).op at hn
  simp only [e, Iso.app_hom, g] at hn
  rw [← hn, ← Category.assoc]
  rw [Scheme.Modules.restrictAdjunction_unit_app_app, Scheme.Modules.restrict_map,
    ← M.presheaf.map_comp, affineSpecSectionsIso_inv_forget]
  exact congrArg (fun k => M.presheaf.map k ≫ e.hom.app ⊤) (Subsingleton.elim _ _)

end ArithCoh.SerreLambda
