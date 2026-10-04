module

public import RequestProject.SerreLambda.EquationYonedaBaseChange

/-!
# The actual semilinear Ext restriction map

The map is the existing exact-functor action on categorical Ext, transported
through the proved quotient and coefficient-module identifications. Its
semilinearity is proved from the literal tensor scalar square, so a scalar
`r` acts after restriction as `ρ r`. No generator coordinates define this map.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TensorProduct

namespace ArithCoh.SerreLambda

open ArithCoh.RelativeCanonical

universe u
variable {B S : Type u} [CommRing B] [CommRing S]

/-- Extension of the coefficient scalar endomorphism is the scalar
endomorphism by its actual image, through the actual tensor identification. -/
theorem equationScalarIdentity_extendScalars (ρ : B →+* S) (r : B) :
    (ModuleCat.extendScalars.{u,u,u} ρ).map (r • 𝟙 (ModuleCat.of B B)) ≫
        (equationTermExtendScalarsIso ρ 0 0).hom =
      (equationTermExtendScalarsIso ρ 0 0).hom ≫
        (ρ r • 𝟙 (ModuleCat.of S S)) := by
  letI := ρ.toAlgebra
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change equationTermBaseChange B S 0 0 ((1 : S) ⊗ₜ[B] (r * x)) =
    ρ r • equationTermBaseChange B S 0 0 ((1 : S) ⊗ₜ[B] x)
  rw [equationTermBaseChange_tmul, equationTermBaseChange_tmul, one_smul, one_smul]
  exact ρ.map_mul r x

/-- Additivity is inherited from the actual exact-functor action on Ext. -/
theorem equationExtExtendScalars_add (ρ : B →+* S) (hρ : ρ.Flat)
    {X Y : ModuleCat.{u} B} {q : ℕ} (e e' : Ext X Y q) :
    equationExtExtendScalars ρ hρ (e + e') =
      equationExtExtendScalars ρ hρ e + equationExtExtendScalars ρ hρ e' := by
  letI : PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} ρ) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hρ
  exact Ext.mapExactFunctor_add (ModuleCat.extendScalars.{u,u,u} ρ) X Y q e e'

/-- Genuine semilinear restriction of actual top Ext. The map is defined
before any regularity assumption and before choosing a normalized generator. -/
def equationExtRestriction (ρ : B →+* S) (hρ : ρ.Flat)
    {n : ℕ} (f : Fin n → B) :
    Ext (equationSyzygy f 0) (ModuleCat.of B B) n →ₛₗ[ρ]
      Ext (equationSyzygy (ρ ∘ f) 0) (ModuleCat.of S S) n where
  toFun e := ((Ext.mk₀ (equationSyzygyExtendScalarsIso ρ hρ f 0).inv).comp
      (equationExtExtendScalars ρ hρ e) (zero_add n)).comp
        (Ext.mk₀ (equationTermExtendScalarsIso ρ 0 0).hom) (add_zero n)
  map_add' e e' := by
    rw [equationExtExtendScalars_add, Ext.comp_add, Ext.add_comp]
  map_smul' r e := by
    rw [Ext.smul_eq_comp_mk₀, equationExtExtendScalars_comp,
      equationExtExtendScalars_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
      Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      equationScalarIdentity_extendScalars ρ r, ← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc_of_second_deg_zero]
    exact (Ext.smul_eq_comp_mk₀ (R := S) _ (ρ r)).symm

@[simp] theorem equationExtRestriction_apply (ρ : B →+* S) (hρ : ρ.Flat)
    {n : ℕ} (f : Fin n → B)
    (e : Ext (equationSyzygy f 0) (ModuleCat.of B B) n) :
    equationExtRestriction ρ hρ f e =
      ((Ext.mk₀ (equationSyzygyExtendScalarsIso ρ hρ f 0).inv).comp
        (equationExtExtendScalars ρ hρ e) (zero_add n)).comp
          (Ext.mk₀ (equationTermExtendScalarsIso ρ 0 0).hom) (add_zero n) := rfl

/-- Semilinearity uses the specified ring homomorphism on the scalar. -/
theorem equationExtRestriction_smul (ρ : B →+* S) (hρ : ρ.Flat)
    {n : ℕ} (f : Fin n → B) (r : B)
    (e : Ext (equationSyzygy f 0) (ModuleCat.of B B) n) :
    equationExtRestriction ρ hρ f (r • e) = ρ r • equationExtRestriction ρ hρ f e :=
  (equationExtRestriction ρ hρ f).map_smulₛₗ r e

/-- The previously proved actual normalized class is preserved by this
specific semilinear map, including the empty equation family. -/
@[simp] theorem equationExtRestriction_generator (ρ : B →+* S) (hρ : ρ.Flat)
    {n : ℕ} (f : Fin n → B) (hf : RegularEquationFamily n f) :
    equationExtRestriction ρ hρ f (equationExtTopGenerator f hf) =
      equationExtTopGenerator (ρ ∘ f) (equationFamily_regular_of_flat ρ hρ f hf) :=
  equationExtTopGenerator_extendScalars ρ hρ f hf

/-- Every actual top Ext class is an ambient scalar multiple of the
proved normalized generator. This reduces restriction comparisons on all
classes to semilinearity and the checked generator identity. -/
theorem equationExtTopGenerator_smul_surjective {n : ℕ} (f : Fin n → B)
    (hf : RegularEquationFamily n f) :
    Function.Surjective (fun r : B => r • equationExtTopGenerator f hf) := by
  intro e
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (equationExtTopQuotientEquiv f hf e)
  refine ⟨r, (equationExtTopQuotientEquiv f hf).injective ?_⟩
  rw [map_smul, equationExtTopGenerator_normalization]
  change Ideal.Quotient.mk (Ideal.span (Set.range f)) r * 1 = equationExtTopQuotientEquiv f hf e
  simpa only [mul_one] using hr

end ArithCoh.SerreLambda
