module

public import RequestProject.ClosedImmersion.SectionModuleComparison
public import RequestProject.RelativeCanonical.AffinePullback
public import RequestProject.SerreLambda.PullbackUnitCoherence

/-!
# Actual affine chart section coordinates

The two affine Spec models are identified with the sections of the original
module sheaf by the existing affineOpenSectionsLinearIso. The geometric unit
and the canonical restriction-composition maps induce the original presheaf
restriction, with its actual restriction-of-scalars action.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u
variable {Y : Scheme.{u}} (M : Y.Modules)

/-- The existing actual affine section comparison, including the canonical
composition of the affine-chart restriction maps. -/
def affineSpecSectionsIso (U : Y.Opens) (hU : IsAffineOpen U) :
    (moduleSpecΓFunctor (R := Γ(Y, U))).obj (M.restrict hU.fromSpec) ≅
      ModuleCat.of Γ(Y, U) Γ(M, U) :=
  (moduleSpecΓFunctor (R := Γ(Y, U))).mapIso
      ((Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app M) ≪≫
    ArithCoh.ClosedImmersion.affineOpenSectionsLinearIso M U hU

/-- The existing affine section comparison is the canonical equality
transport, as an equality of actual additive-group morphisms. -/
theorem affineSpecSectionsIso_forget (U : Y.Opens) (hU : IsAffineOpen U) :
    (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map (affineSpecSectionsIso M U hU).hom =
      M.presheaf.map (eqToHom (show U = hU.fromSpec ''ᵁ ⊤ by simp)).op := by
  change M.presheaf.map (eqToHom (show U.ι ''ᵁ (hU.isoSpec.inv ''ᵁ ⊤) =
      hU.fromSpec ''ᵁ ⊤ by simp only [IsAffineOpen.fromSpec, Scheme.Hom.comp_image])).op ≫
    (M.restrict U.ι).presheaf.map
      (eqToHom (show (⊤ : U.toScheme.Opens) = hU.isoSpec.inv ''ᵁ ⊤ by simp)).op ≫
    M.presheaf.map (eqToHom U.ι_image_top.symm).op = _
  rw [Scheme.Modules.restrict_map, ← M.presheaf.map_comp, ← M.presheaf.map_comp]
  congr 1

/-- The pointwise form follows only after composing the actual morphisms. -/
theorem affineSpecSectionsIso_apply (U : Y.Opens) (hU : IsAffineOpen U)
    (x : Γ(M.restrict hU.fromSpec, ⊤)) :
    (affineSpecSectionsIso M U hU).hom x =
      M.presheaf.map (eqToHom (show U = hU.fromSpec ''ᵁ ⊤ by simp)).op x :=
  ConcreteCategory.congr_hom (affineSpecSectionsIso_forget M U hU) x

end ArithCoh.SerreLambda
