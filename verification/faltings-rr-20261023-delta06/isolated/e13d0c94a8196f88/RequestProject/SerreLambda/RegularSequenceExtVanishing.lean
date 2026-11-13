module

public import RequestProject.SerreLambda.RegularSequenceExt
public import RequestProject.SerreLambda.RegularSequenceHomExactness

/-!
# Vanishing of actual categorical Ext away from the codimension

Lower-degree vanishing is transported from the actual Hom complex through
the retained-row Yoneda maps. Higher-degree vanishing uses the proved finite
projective-dimension bound. Neither direction is inferred from the top-rank
calculation alone. These are the nonnegative Ext groups of the actual modules.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ArithCoh.SerreLambda

open ArithCoh.RelativeCanonical

universe u

variable {B : Type u} [CommRing B] {n : ℕ}

/-- The factorisation of each actual differential through its actual image. -/
theorem equationResolutionProjection_inclusion (f : Fin n → B) (q : ℕ) :
    equationResolutionProjection f (q + 1) ≫ equationResolutionInclusion f q =
      ModuleCat.ofHom (equationDifferential f q) := rfl

/-- Every differential is killed by the next quotient projection. -/
theorem equationResolutionProjection_differential (f : Fin n → B) (q : ℕ) :
    ModuleCat.ofHom (equationDifferential f q) ≫ equationResolutionProjection f q = 0 := by
  rw [← equationResolutionProjection_inclusion, Category.assoc,
    equationResolutionInclusion_projection, Limits.comp_zero]

theorem equationExt_zero_degree (f : Fin n → B)
    (hf : RegularEquationFamily n f) (hn : 0 < n)
    (e : Ext (equationSyzygy f 0) (ModuleCat.of B B) 0) : e = 0 := by
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).surjective e
  have hφ : φ = 0 := by
    let ψ : EquationHomTerm B n 0 :=
      φ.hom.comp (equationAugmentation f)
    have hc : equationHomDifferential f 0 ψ = 0 := by
      apply LinearMap.ext
      intro x
      change φ.hom (equationAugmentation f (equationDifferential f 0 x)) = 0
      rw [(equationAugmentation_exact f _).mpr ⟨x, rfl⟩, map_zero]
    have hz := equationHom_zero_cycle f hf hn ψ hc
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := equationAugmentation_surjective f x
    exact LinearMap.congr_fun hz y
  rw [hφ, Ext.mk₀_zero]

/-- Every positive Ext class below the codimension is zero, using the
actual Hom coboundary to exhibit the preceding-term map in the Yoneda kernel. -/
theorem equationExt_positive_below_top (f : Fin n → B)
    (hf : RegularEquationFamily n f) (q : ℕ) (hq : q + 1 < n)
    (e : Ext (equationSyzygy f 0) (ModuleCat.of B B) (q + 1)) : e = 0 := by
  obtain ⟨φ, rfl⟩ := equationExtensionMap_surjective f hf q (ModuleCat.of B B) e
  let ψ : EquationHomTerm B n (q + 1) :=
    (equationResolutionProjection f (q + 1) ≫ φ).hom
  have hc : equationHomDifferential f (q + 1) ψ = 0 := by
    have h : ModuleCat.ofHom (equationDifferential f (q + 1)) ≫
        (equationResolutionProjection f (q + 1) ≫ φ) = 0 := by
      rw [← Category.assoc, equationResolutionProjection_differential, Limits.zero_comp]
    exact ModuleCat.hom_ext_iff.mp h
  obtain ⟨χ, hχ⟩ := equationHom_exact_below_top f hf q hq ψ hc
  apply (equationExtensionMap_eq_zero_iff f hf q _ φ).mpr
  refine ⟨ModuleCat.ofHom χ, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨z, x, rfl⟩
  exact LinearMap.congr_fun hχ x

theorem equationExt_below_top (f : Fin n → B)
    (hf : RegularEquationFamily n f) (q : ℕ) (hq : q < n)
    (e : Ext (equationSyzygy f 0) (ModuleCat.of B B) q) : e = 0 := by
  cases q with
  | zero => exact equationExt_zero_degree f hf hq e
  | succ q => exact equationExt_positive_below_top f hf q hq e

/-- Above the codimension, actual Ext vanishes by the finite-resolution
bound whose proof retained every actual terminal image. -/
theorem equationExt_above_top (f : Fin n → B)
    (hf : RegularEquationFamily n f) (q : ℕ) (hq : n < q)
    (e : Ext (equationSyzygy f 0) (ModuleCat.of B B) q) : e = 0 := by
  letI : HasProjectiveDimensionLE (equationSyzygy f 0) n :=
    equationQuotient_hasProjectiveDimensionLE f hf
  exact e.eq_zero_of_hasProjectiveDimensionLT (n + 1) (by omega)

/-- All actual nonnegative Ext degrees other than the codimension vanish. -/
theorem equationExt_eq_zero_of_ne_top (f : Fin n → B)
    (hf : RegularEquationFamily n f) (q : ℕ) (hq : q ≠ n)
    (e : Ext (equationSyzygy f 0) (ModuleCat.of B B) q) : e = 0 := by
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · exact equationExt_below_top f hf q hlt e
  · exact equationExt_above_top f hf q hgt e

end ArithCoh.SerreLambda
