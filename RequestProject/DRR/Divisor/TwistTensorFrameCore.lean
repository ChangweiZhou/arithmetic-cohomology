module
public import RequestProject.DRR.Divisor.ClosedUnitEpi

/-! Original scalar and restriction-frame lemmas for ideal multiplication. -/
@[expose] public section
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.RelativeCanonical ArithCoh.ProjectiveFiniteness
namespace ArithCoh.DRR.Divisor

set_option quotPrecheck false in
/-- The unit `F ⟶ f_* f^* F` of the actual pullback/pushforward adjunction. -/
local notation "η" f => (Scheme.Modules.pullbackPushforwardAdjunction f).unit

section Smul

variable {X D : Scheme.{u}} (ι : D ⟶ X)

/-- Sections of `M.restrict U.ι` over `V` are sections of `M` over `U.ι ''ᵁ V`, with the same
module structure. -/
lemma restrict_smul (M : X.Modules) (U : X.Opens) (V : U.toScheme.Opens) (b : Γ(U.toScheme, V))
    (m : Γ(M.restrict U.ι, V)) :
    b • m = (show Γ(M, U.ι ''ᵁ V) from
      (show Γ(X, U.ι ''ᵁ V) from b) • (show Γ(M, U.ι ''ᵁ V) from m)) := by
  change ((U.ι.appIso V).inv b) • (show Γ(M, U.ι ''ᵁ V) from m) = _
  rw [Scheme.Opens.ι_appIso]
  rfl

/-- On `ι_* M`, a section `a` of `𝒪_X` acts through `ι^♯ a`. -/
lemma pushforward_smul (M : D.Modules) (W : X.Opens) (a : Γ(X, W))
    (m : Γ((Scheme.Modules.pushforward ι).obj M, W)) :
    a • m = (show Γ(M, ι ⁻¹ᵁ W) from (ι.app W a) • (show Γ(M, ι ⁻¹ᵁ W) from m)) := rfl

/-- **The unit kills the ideal.** If `ι^♯ a = 0` then `η_N (a • s) = 0`. -/
lemma unit_app_smul_eq_zero (N : X.Modules) (W : X.Opens) (a : Γ(X, W)) (ha : ι.app W a = 0)
    (s : Γ(N, W)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app N).app W (a • s) = 0 := by
  rw [Scheme.Modules.Hom.app_smul, pushforward_smul, ha, zero_smul]

end Smul

section Frame

variable {X D : Scheme.{u}} (ι : D ⟶ X)

/-- An isomorphism of `𝒪_X`-modules is injective on sections. -/
lemma app_injective_of_isIso {Y : Scheme.{u}} {M N : Y.Modules} (f : M ⟶ N) (hf : IsIso f)
    (W : Y.Opens) : Function.Injective (f.app W) :=
  (ConcreteCategory.bijective_of_isIso (f.app W)).1

/-- **Frame lemma, vanishing direction.** Let `t : N|_U ≅ 𝒪_U`. If a section `s` of `N` over `W`
dies in `ι_* ι^* N`, then `ι^♯` kills the `t`-coordinate of `s` on `U.ι ''ᵁ (U.ι ⁻¹ᵁ W)`. -/
theorem app_coord_eq_zero_of_unit_app_eq_zero (N : X.Modules) (U : X.Opens)
    (t : N.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) (W : X.Opens)
    (s : Γ(N, W)) (hs : ((η ι).app N).app W s = 0) :
    ι.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ W)) ((t.hom.app (U.ι ⁻¹ᵁ W)
      (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s) : Γ(X, U.ι ''ᵁ (U.ι ⁻¹ᵁ W)))) =
        0 := by
  obtain ⟨e₁, he₁, h₁⟩ := exists_unit_factor (ι ∣_ U) U.ι ((ι ⁻¹ᵁ U).ι ≫ ι)
    (morphismRestrict_ι ι U) N
  obtain ⟨e₂, he₂, h₂⟩ := exists_unit_factor (ι ⁻¹ᵁ U).ι ι ((ι ⁻¹ᵁ U).ι ≫ ι) rfl N
  have hsq := congrArg (fun f => f.app W s) (h₂.symm.trans h₁)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hsq
  rw [hs, map_zero, map_zero] at hsq
  -- The unit of `ι ∣_ U` at `U.ι^* N` kills the image of `s`.
  have h1 : ((η (ι ∣_ U)).app ((Scheme.Modules.pullback U.ι).obj N)).app (U.ι ⁻¹ᵁ W)
      (((η U.ι).app N).app W s) = 0 := by
    apply app_injective_of_isIso e₁ he₁ W
    rw [map_zero]
    exact hsq.symm
  rw [← ArithCoh.SerreLambda.pullbackUnit_restrict U.ι N, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, Scheme.Modules.restrictAdjunction_unit_app_app,
    Scheme.Modules.pushforward_map_app] at h1
  have h1' : ((η (ι ∣_ U)).app ((Scheme.Modules.pullback U.ι).obj N)).app (U.ι ⁻¹ᵁ W)
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app N).app
        (U.ι ⁻¹ᵁ W) (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s)) = 0 := h1
  -- Transport along `τ : U.ι^* N ≅ 𝒪_U`.
  have hnat := congrArg
    (fun f => f.app (U.ι ⁻¹ᵁ W) (((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app N).app
      (U.ι ⁻¹ᵁ W) (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s)))
    ((η (ι ∣_ U)).naturality ((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app N ≫ t.hom))
  simp only [Functor.id_map, Functor.comp_map, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply] at hnat
  rw [h1', map_zero] at hnat
  have hτ : ((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app N).app (U.ι ⁻¹ᵁ W)
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app N).app (U.ι ⁻¹ᵁ W)
        (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s)) =
      N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, ← NatTrans.comp_app,
      Iso.hom_inv_id]
    rfl
  have hnat' : ((η (ι ∣_ U)).app (SheafOfModules.unit U.toScheme.ringCatSheaf)).app (U.ι ⁻¹ᵁ W)
      (t.hom.app (U.ι ⁻¹ᵁ W) (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s)) = 0 := by
    rw [← hτ]
    exact hnat
  -- At `𝒪_U` the unit is the structure map of `ι ∣_ U`.
  have h2 := congrArg (fun f => f.app (U.ι ⁻¹ᵁ W)
      (t.hom.app (U.ι ⁻¹ᵁ W) (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s)))
    (unit_app_unit_comp (ι ∣_ U))
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h2
  have h3 : (ι ∣_ U).app (U.ι ⁻¹ᵁ W) ((t.hom.app (U.ι ⁻¹ᵁ W)
      (N.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s) : Γ(U.toScheme, U.ι ⁻¹ᵁ W))) =
        0 := by
    refine h2.symm.trans ?_
    refine (congrArg _ hnat').trans ?_
    exact map_zero _
  rw [morphismRestrict_app, CommRingCat.comp_apply] at h3
  have hinj := ConcreteCategory.bijective_of_isIso
    (D.presheaf.map (eqToHom (image_morphismRestrict_preimage ι U (U.ι ⁻¹ᵁ W))).op)
  exact hinj.1 (h3.trans (map_zero _).symm)

end Frame

end ArithCoh.DRR.Divisor
