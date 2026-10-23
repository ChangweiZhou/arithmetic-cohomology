module

public import RequestProject.SerreLambda.ExtSheafCoefficientRestriction

/-! The actual flat coefficient restriction on top Ext is invertible after
extension of quotient scalars. Its inverse uses the proved normalized Ext
generator and the genuine quotient-linear Ext coordinate. In particular the
Ext arrow remains the previously defined exact-functor map throughout. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TensorProduct
open scoped ChangeOfRings

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ExtEquationChange

variable {B S : Type} [CommRing B] [CommRing S] {n : ℕ}

local instance equationTopExtQuotientModule (f : Fin n → B) :
    Module (B ⧸ familyIdeal f) (Ext (equationSyzygy f 0) (ModuleCat.of B B) n) :=
  quotientExtModule (familyIdeal f) (ModuleCat.of B B) n

/-- The existing genuine quotient-linear coordinate in the bundled module. -/
def equationExtModuleCoordinate (f : Fin n → B)
    (hf : RegularEquationFamily n f) :
    equationTopExtModule f ≃ₗ[B ⧸ familyIdeal f] B ⧸ familyIdeal f :=
  equationExtTopQuotientLinearEquiv f hf

theorem equationExtModuleCoordinate_generator (f : Fin n → B)
    (hf : RegularEquationFamily n f) :
    equationExtModuleCoordinate f hf (equationExtTopGenerator f hf) = 1 :=
  equationExtTopGenerator_normalization f hf

theorem equationExtModule_eq_coordinate_smul (f : Fin n → B)
    (hf : RegularEquationFamily n f) (e : equationTopExtModule f) :
    e = equationExtModuleCoordinate f hf e •
      (equationExtTopGenerator f hf : equationTopExtModule f) := by
  apply (equationExtModuleCoordinate f hf).injective
  rw [map_smul, equationExtModuleCoordinate_generator, smul_eq_mul, mul_one]

/-- The concrete inverse sends an actual target Ext class to its genuine
quotient coordinate times the tensor unit of the normalized source class. -/
def equationExtBaseChangeInv (ρ : B →+* S) (hρ : ρ.Flat)
    (f : Fin n → B) (hf : RegularEquationFamily n f) :
    equationTopExtModule (ρ ∘ f) ⟶
      (ModuleCat.extendScalars (equationQuotientCoeffMap ρ f)).obj
        (equationTopExtModule f) :=
  ModuleCat.ofHom
    ((equationExtModuleCoordinate (ρ ∘ f)
      (equationFamily_regular_of_flat ρ hρ f hf)).toLinearMap.smulRight
        ((1 : S ⧸ familyIdeal (ρ ∘ f)) ⊗ₜ[B ⧸ familyIdeal f,equationQuotientCoeffMap ρ f]
          (equationExtTopGenerator f hf : equationTopExtModule f)))

/-- The inverse recovers the actual tensor generator. -/
@[simp] theorem equationExtBaseChangeInv_generator (ρ : B →+* S) (hρ : ρ.Flat)
    (f : Fin n → B) (hf : RegularEquationFamily n f) :
    equationExtBaseChangeInv ρ hρ f hf
        (equationExtTopGenerator (ρ ∘ f) (equationFamily_regular_of_flat ρ hρ f hf)) =
      (1 : S ⧸ familyIdeal (ρ ∘ f)) ⊗ₜ[B ⧸ familyIdeal f,equationQuotientCoeffMap ρ f]
        (equationExtTopGenerator f hf : equationTopExtModule f) := by
  change equationExtModuleCoordinate (ρ ∘ f)
      (equationFamily_regular_of_flat ρ hρ f hf)
      (equationExtTopGenerator (ρ ∘ f) (equationFamily_regular_of_flat ρ hρ f hf)) •
    (((1 : S ⧸ familyIdeal (ρ ∘ f)) ⊗ₜ[B ⧸ familyIdeal f,equationQuotientCoeffMap ρ f]
      (equationExtTopGenerator f hf : equationTopExtModule f)) :
        (ModuleCat.extendScalars (equationQuotientCoeffMap ρ f)).obj
          (equationTopExtModule f)) = _
  rw [equationExtModuleCoordinate_generator, one_smul]

/-- The inverse followed after the original coefficient map is exactly the
extension-of-scalars unit, on every Ext class. -/
theorem equationExtBaseChangeInv_restriction (ρ : B →+* S) (hρ : ρ.Flat)
    (f : Fin n → B) (hf : RegularEquationFamily n f) :
    equationExtRestrictionHom ρ hρ f ≫
        (ModuleCat.restrictScalars (equationQuotientCoeffMap ρ f)).map
          (equationExtBaseChangeInv ρ hρ f hf) =
      (ModuleCat.extendRestrictScalarsAdj (equationQuotientCoeffMap ρ f)).unit.app
        (equationTopExtModule f) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro e
  have hgen :
      (equationExtRestrictionHom ρ hρ f ≫
        (ModuleCat.restrictScalars (equationQuotientCoeffMap ρ f)).map
          (equationExtBaseChangeInv ρ hρ f hf)).hom
          (equationExtTopGenerator f hf) =
      ((ModuleCat.extendRestrictScalarsAdj (equationQuotientCoeffMap ρ f)).unit.app
        (equationTopExtModule f)).hom (equationExtTopGenerator f hf) := by
    change equationExtBaseChangeInv ρ hρ f hf
      (equationExtRestriction ρ hρ f (equationExtTopGenerator f hf)) = _
    rw [equationExtRestriction_generator]
    exact equationExtBaseChangeInv_generator ρ hρ f hf
  rw [equationExtModule_eq_coordinate_smul f hf e, map_smul, map_smul, hgen]
  rfl

/-- The actual base-change arrow followed by its explicit inverse is the identity. -/
theorem equationExtBaseChangeMap_comp_inv (ρ : B →+* S) (hρ : ρ.Flat)
    (f : Fin n → B) (hf : RegularEquationFamily n f) :
    equationExtBaseChangeMap ρ hρ f ≫ equationExtBaseChangeInv ρ hρ f hf = 𝟙 _ := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro e
  change equationExtBaseChangeInv ρ hρ f hf
    (equationExtBaseChangeMap ρ hρ f
      ((1 : S ⧸ familyIdeal (ρ ∘ f)) ⊗ₜ[B ⧸ familyIdeal f,equationQuotientCoeffMap ρ f] e)) = _
  rw [equationExtBaseChangeMap_one_tmul]
  exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp
    (equationExtBaseChangeInv_restriction ρ hρ f hf)) e

/-- The explicit inverse followed by the actual base-change arrow is the identity. -/
theorem equationExtBaseChangeInv_comp_map (ρ : B →+* S) (hρ : ρ.Flat)
    (f : Fin n → B) (hf : RegularEquationFamily n f) :
    equationExtBaseChangeInv ρ hρ f hf ≫ equationExtBaseChangeMap ρ hρ f = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro e
  change equationExtBaseChangeMap ρ hρ f
    (equationExtModuleCoordinate (ρ ∘ f) (equationFamily_regular_of_flat ρ hρ f hf) e •
      (((1 : S ⧸ familyIdeal (ρ ∘ f)) ⊗ₜ[B ⧸ familyIdeal f,equationQuotientCoeffMap ρ f]
        (equationExtTopGenerator f hf : equationTopExtModule f)) :
          (ModuleCat.extendScalars (equationQuotientCoeffMap ρ f)).obj
            (equationTopExtModule f))) = e
  rw [map_smul, equationExtBaseChangeMap_one_tmul, equationExtRestriction_generator]
  exact (equationExtModule_eq_coordinate_smul (ρ ∘ f)
    (equationFamily_regular_of_flat ρ hρ f hf) e).symm

/-- The genuine tensor map is the forward morphism of this explicit isomorphism. -/
def equationExtBaseChangeIso (ρ : B →+* S) (hρ : ρ.Flat)
    (f : Fin n → B) (hf : RegularEquationFamily n f) :
    (ModuleCat.extendScalars (equationQuotientCoeffMap ρ f)).obj (equationTopExtModule f) ≅
      equationTopExtModule (ρ ∘ f) where
  hom := equationExtBaseChangeMap ρ hρ f
  inv := equationExtBaseChangeInv ρ hρ f hf
  hom_inv_id := equationExtBaseChangeMap_comp_inv ρ hρ f hf
  inv_hom_id := equationExtBaseChangeInv_comp_map ρ hρ f hf

/-- Flat restriction gives an isomorphism for the already defined actual Ext map. -/
theorem equationExtBaseChangeMap_isIso (ρ : B →+* S) (hρ : ρ.Flat)
    (f : Fin n → B) (hf : RegularEquationFamily n f) :
    IsIso (equationExtBaseChangeMap ρ hρ f) :=
  (equationExtBaseChangeIso ρ hρ f hf).isIso_hom

/-- The already defined actual pullback restriction of the Ext sheaf is invertible. -/
theorem equationExtTildeRestriction_isIso (ρ : B →+* S) (hρ : ρ.Flat)
    (f : Fin n → B) (hf : RegularEquationFamily n f) :
    IsIso (equationExtTildeRestriction ρ hρ f) := by
  letI := equationExtBaseChangeMap_isIso ρ hρ f hf
  change IsIso ((affineTildePullbackIso
    (CommRingCat.ofHom (equationQuotientCoeffMap ρ f))).hom.app (equationTopExtModule f) ≫
      (tilde.functor (CommRingCat.of (S ⧸ familyIdeal (ρ ∘ f)))).map
        (equationExtBaseChangeMap ρ hρ f))
  infer_instance

end ArithCoh.SerreLambda
