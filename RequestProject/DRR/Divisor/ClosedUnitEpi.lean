module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import RequestProject.ClosedImmersion.ExactPushforward
public import RequestProject.RelativeCanonical.ConormalSheaf
public import RequestProject.SerreLambda.PullbackUnitCoherence

/-!
# CUBE-H2 (a): restriction to a closed subscheme is an epimorphism

Let `ι : D ⟶ X` be a closed immersion and `N` an `𝒪_X`-module which is locally isomorphic to
`𝒪_X`. The unit of the actual pullback/pushforward adjunction

`η_N : N ⟶ ι_* ι^* N`

is an epimorphism of `𝒪_X`-modules (`closedImmersion_unit_epi`). Its kernel `N(-D)` therefore fits
into the insertion sequence `0 → N(-D) → N → ι_* ι^* N → 0` (`DRR/Divisor/Insertion.lean`).

The proof uses only Mathlib's pullback (a left adjoint, with no explicit formula for its sections)
and the existing restriction/pullback coherence lemmas.

* `epi_of_locally_surjective`, `locally_surjective_of_epi`: a morphism of `𝒪_X`-modules is an
  epimorphism iff it is locally surjective on sections.
* `structureSheafMap_epi`: `𝒪_X ⟶ ι_* 𝒪_D` is an epimorphism, because `Γ(U, 𝒪_X) → Γ(ι⁻¹U, 𝒪_D)`
  is surjective on affine opens `U`.
* `unit_app_unit_epi`: hence `η_{𝒪_X}` is an epimorphism. It differs from `𝒪_X ⟶ ι_* 𝒪_D` by
  the canonical isomorphism `ι^* 𝒪_X ≅ 𝒪_D`.
* `epi_of_epi_restrict`: epimorphisms are local on `X`.
* `restrict_unit_epi`: on an open `U` with `N|_U ≅ 𝒪_U`, the restriction of `η_N` to `U` is an
  epimorphism. The unit of `j' ≫ ι = ι|_U ≫ j` is factored in the two ways allowed by
  `pullbackUnit_comp_hom`, and then restricted to `U`.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

set_option quotPrecheck false in
/-- The unit `F ⟶ f_* f^* F` of the actual pullback/pushforward adjunction. -/
local notation "η" f => (Scheme.Modules.pullbackPushforwardAdjunction f).unit

local instance divisorHasSheafify {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) :
    HasSheafify J AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := J) (D := AddCommGrpCat.{u})

local instance divisorHasWeakSheafify {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) : HasWeakSheafify J AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

section LocalSurjectivity

variable {X : Scheme.{u}}

/-- **Locally surjective morphisms of `𝒪_X`-modules are epimorphisms.** -/
theorem epi_of_locally_surjective {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ (U : X.Opens) (t : Γ(N, U)) (x : X), x ∈ U →
      ∃ (V : X.Opens) (hVU : V ≤ U), x ∈ V ∧
        ∃ s : Γ(M, V), φ.app V s = N.presheaf.map (homOfLE hVU).op t) :
    Epi φ := by
  apply (SheafOfModules.toSheaf.{u} X.ringCatSheaf).epi_of_epi_map
  apply (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u}
    ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).map φ)).1
  apply (TopCat.Presheaf.isLocallySurjective_iff _).2
  intro U t x hx
  obtain ⟨V, hVU, hxV, s, hs⟩ := h U t x hx
  exact ⟨V, homOfLE hVU, ⟨s, hs⟩, hxV⟩

/-- **Epimorphisms of `𝒪_X`-modules are locally surjective.** -/
theorem locally_surjective_of_epi {M N : X.Modules} (φ : M ⟶ N) [Epi φ] (U : X.Opens)
    (t : Γ(N, U)) (x : X) (hx : x ∈ U) :
    ∃ (V : X.Opens) (hVU : V ≤ U), x ∈ V ∧
      ∃ s : Γ(M, V), φ.app V s = N.presheaf.map (homOfLE hVU).op t := by
  haveI := ArithCoh.ClosedImmersion.modulesToAb_preservesFiniteColimits X
  have hφ : Epi ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).map φ) := inferInstance
  have hls := (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} _).2 hφ
  obtain ⟨V, i, ⟨s, hs⟩, hxV⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).1 hls U t x hx
  exact ⟨V, leOfHom i, hxV, s, hs⟩

/-- **Epimorphisms are local.** If every point has an open neighbourhood on which the restriction
of `φ` is an epimorphism, then `φ` is an epimorphism. -/
theorem epi_of_epi_restrict {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Epi ((Scheme.Modules.restrictFunctor U.ι).map φ)) :
    Epi φ := by
  apply epi_of_locally_surjective
  intro U₀ t x hx
  obtain ⟨U, hxU, hepi⟩ := h x
  have hV' : U.ι ''ᵁ (U.ι ⁻¹ᵁ U₀) ≤ U₀ := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact inf_le_right
  let x' : U.toScheme := ⟨x, hxU⟩
  have hx' : x' ∈ U.ι ⁻¹ᵁ U₀ := hx
  let t' : Γ((Scheme.Modules.restrictFunctor U.ι).obj N, U.ι ⁻¹ᵁ U₀) :=
    N.presheaf.map (homOfLE hV').op t
  obtain ⟨V'', hV'', hx'', s, hs⟩ := locally_surjective_of_epi
    ((Scheme.Modules.restrictFunctor U.ι).map φ) (U.ι ⁻¹ᵁ U₀) t' x' hx'
  have hmem : x ∈ U.ι ''ᵁ V'' := ⟨x', hx'', rfl⟩
  have hle : U.ι ''ᵁ V'' ≤ U₀ := (Scheme.Hom.image_mono U.ι hV'').trans hV'
  refine ⟨U.ι ''ᵁ V'', hle, hmem, s, ?_⟩
  have e1 : ((Scheme.Modules.restrictFunctor U.ι).map φ).app V'' s = φ.app (U.ι ''ᵁ V'') s := rfl
  have e2 : ((Scheme.Modules.restrictFunctor U.ι).obj N).presheaf.map (homOfLE hV'').op t' =
      N.presheaf.map (homOfLE (Scheme.Hom.image_mono U.ι hV'')).op t' := rfl
  rw [← e1, hs, e2]
  change N.presheaf.map _ (N.presheaf.map _ t) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

end LocalSurjectivity

section StructureMap

variable {X D : Scheme.{u}} (ι : D ⟶ X)

/-- On an affine open `U`, `Γ(U, 𝒪_X) → Γ(ι⁻¹U, 𝒪_D)` is surjective for a closed immersion. -/
theorem structureSheafMap_app_surjective [IsClosedImmersion ι] (U : X.Opens)
    (hU : IsAffineOpen U) :
    Function.Surjective (Scheme.Modules.Hom.app (X := X) (structureSheafMap ι) U) := by
  intro b
  obtain ⟨a, ha⟩ := ι.app_surjective U hU b
  exact ⟨a, ha⟩

/-- **`𝒪_X ⟶ ι_* 𝒪_D` is an epimorphism for a closed immersion `ι`.** -/
theorem structureSheafMap_epi [IsClosedImmersion ι] :
    Epi (C := X.Modules) (structureSheafMap ι) := by
  apply epi_of_locally_surjective
  intro U t x hx
  obtain ⟨V, hV, hxV, hVU⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hx
  obtain ⟨s, hs⟩ := structureSheafMap_app_surjective ι V hV
    (((Scheme.Modules.pushforward ι).obj (SheafOfModules.unit D.ringCatSheaf)).presheaf.map
      (homOfLE hVU).op t)
  exact ⟨V, hVU, hxV, s, hs⟩

/-- `Opens.map f.base` is final, since it preserves the terminal open. -/
instance opensMap_final {Y Z : Scheme.{u}} (f : Y ⟶ Z) : (Opens.map f.base).Final := by
  let T : Discrete PUnit.{u + 1} ⥤ Z.Opens := Functor.fromPUnit (⊤ : Z.Opens)
  haveI : T.Final := Functor.final_fromPUnit_of_isTerminal isTerminalTop
  haveI : (T ⋙ Opens.map f.base).Final := by
    change ((Functor.fromPUnit (⊤ : Y.Opens)) : Discrete PUnit.{u + 1} ⥤ Y.Opens).Final
    exact Functor.final_fromPUnit_of_isTerminal isTerminalTop
  exact Functor.final_of_final_comp T _

instance isIso_pullbackObjUnitToUnit :
    IsIso (C := D.Modules) (SheafOfModules.pullbackObjUnitToUnit ι.toRingCatSheafHom) :=
  SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (F := Opens.map ι.base) ι.toRingCatSheafHom

/-- The unit at `𝒪_X`, followed by `ι_*` of the canonical isomorphism `ι^* 𝒪_X ≅ 𝒪_D`, is the
structure map `𝒪_X ⟶ ι_* 𝒪_D`. -/
theorem unit_app_unit_comp :
    (η ι).app (SheafOfModules.unit X.ringCatSheaf) ≫
      (Scheme.Modules.pushforward ι).map
        (SheafOfModules.pullbackObjUnitToUnit ι.toRingCatSheafHom) =
    structureSheafMap ι := by
  have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    ι.toRingCatSheafHom
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- **The unit `η_{𝒪_X} : 𝒪_X ⟶ ι_* ι^* 𝒪_X` is an epimorphism.** -/
instance unit_app_unit_epi [IsClosedImmersion ι] :
    Epi ((η ι).app (SheafOfModules.unit X.ringCatSheaf)) := by
  haveI := structureSheafMap_epi ι
  have h : (η ι).app (SheafOfModules.unit X.ringCatSheaf) =
      structureSheafMap ι ≫ inv ((Scheme.Modules.pushforward ι).map
        (SheafOfModules.pullbackObjUnitToUnit ι.toRingCatSheafHom)) := by
    rw [← unit_app_unit_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

end StructureMap

section Transport

/-- Being an epimorphism for the unit is invariant under isomorphism of the module. -/
theorem unit_app_epi_of_iso {A B : Scheme.{u}} (f : A ⟶ B) {P Q : B.Modules} (e : P ≅ Q)
    [Epi ((η f).app Q)] : Epi ((η f).app P) := by
  have h : (η f).app P = e.hom ≫ (η f).app Q ≫
      (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback f).map e.inv) := by
    have := (η f).naturality e.inv
    simp only [Functor.id_map, Functor.comp_map] at this
    rw [← this, Iso.hom_inv_id_assoc]
  rw [h]
  infer_instance

/-- **The unit of a composite.** If `f ≫ g = c`, the unit of `c` is the unit of `g`, followed by
`g_*` of the unit of `f`, followed by an isomorphism. -/
theorem exists_unit_factor {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (c : A ⟶ C)
    (hfg : f ≫ g = c) (F : C.Modules) :
    ∃ e : (Scheme.Modules.pushforward g).obj ((Scheme.Modules.pushforward f).obj
        ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj F))) ⟶
        (Scheme.Modules.pushforward c).obj ((Scheme.Modules.pullback c).obj F),
      IsIso e ∧ (η c).app F = (η g).app F ≫
        (Scheme.Modules.pushforward g).map ((η f).app ((Scheme.Modules.pullback g).obj F)) ≫ e := by
  subst hfg
  refine ⟨(Scheme.Modules.pushforwardComp f g).hom.app _ ≫
    (Scheme.Modules.pushforward (f ≫ g)).map ((Scheme.Modules.pullbackComp f g).hom.app F),
    inferInstance, ?_⟩
  rw [← ArithCoh.SerreLambda.pullbackUnit_comp_hom f g F, Adjunction.comp_unit_app]
  simp only [Category.assoc]

end Transport

section Restriction

variable {X : Scheme.{u}} (U : X.Opens)

/-- The restriction of the unit of `U.ι` to `U` is an isomorphism. -/
theorem restrict_unit_open_isIso (N : X.Modules) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map ((η U.ι).app N)) := by
  rw [← ArithCoh.SerreLambda.pullbackUnit_restrict, Functor.map_comp]
  have h := (Scheme.Modules.restrictAdjunction U.ι).left_triangle_components N
  have : (Scheme.Modules.restrictFunctor U.ι).map
      ((Scheme.Modules.restrictAdjunction U.ι).unit.app N) =
      inv ((Scheme.Modules.restrictAdjunction U.ι).counit.app
        ((Scheme.Modules.restrictFunctor U.ι).obj N)) := by
    rw [← cancel_mono ((Scheme.Modules.restrictAdjunction U.ι).counit.app
      ((Scheme.Modules.restrictFunctor U.ι).obj N)), IsIso.inv_hom_id]
    exact h
  rw [this]
  infer_instance

/-- Restricting `j_* g` back to `U` preserves epimorphisms. -/
theorem restrict_pushforward_epi {P Q : U.toScheme.Modules} (g : P ⟶ Q) [Epi g] :
    Epi ((Scheme.Modules.restrictFunctor U.ι).map ((Scheme.Modules.pushforward U.ι).map g)) := by
  have h := (Scheme.Modules.restrictAdjunction U.ι).counit.naturality g
  simp only [Functor.comp_map, Functor.id_map] at h
  have : (Scheme.Modules.restrictFunctor U.ι).map ((Scheme.Modules.pushforward U.ι).map g) =
      (Scheme.Modules.restrictAdjunction U.ι).counit.app P ≫ g ≫
        inv ((Scheme.Modules.restrictAdjunction U.ι).counit.app Q) := by
    rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [this]
  infer_instance

/-- A morphism `A ⟶ B` between equal opens is an isomorphism. -/
lemma isIso_homOfLE {A B : X.Opens} (h : A ≤ B) (h' : B ≤ A) : IsIso (homOfLE h) :=
  ⟨⟨homOfLE h', Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

variable {D : Scheme.{u}} (ι : D ⟶ X)

/-- For an open `U` and the open immersion `j' : ι⁻¹U ⟶ D`, the restriction to `U` of
`ι_*` of the unit of `j'` is an isomorphism: every open of `U` pulls back into `ι⁻¹U`. -/
theorem restrict_pushforward_unit_isIso (M : D.Modules) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map
      ((Scheme.Modules.pushforward ι).map ((η (ι ⁻¹ᵁ U).ι).app M))) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro V
  let W : D.Opens := ι ⁻¹ᵁ (U.ι ''ᵁ V)
  have hW : W ≤ ι ⁻¹ᵁ U := Scheme.Hom.preimage_mono ι (U.ι_image_le V)
  change IsIso (((η (ι ⁻¹ᵁ U).ι).app M).app W)
  rw [← ArithCoh.SerreLambda.pullbackUnit_restrict, Scheme.Modules.Hom.comp_app]
  have hle : W ≤ (ι ⁻¹ᵁ U).ι ''ᵁ ((ι ⁻¹ᵁ U).ι ⁻¹ᵁ W) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact le_inf hW le_rfl
  haveI : IsIso (((Scheme.Modules.restrictAdjunction (ι ⁻¹ᵁ U).ι).unit.app M).app W) := by
    rw [Scheme.Modules.restrictAdjunction_unit_app_app]
    haveI := isIso_homOfLE (((ι ⁻¹ᵁ U).ι).image_preimage_le W) hle
    infer_instance
  infer_instance

/-- **The unit of a closed immersion, restricted to an open where the module is trivial, is an
epimorphism.** -/
theorem restrict_unit_epi [IsClosedImmersion ι] (N : X.Modules)
    (e : N.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    Epi ((Scheme.Modules.restrictFunctor U.ι).map ((η ι).app N)) := by
  -- The two factorisations of the unit of `(ι⁻¹U).ι ≫ ι = ι ∣_ U ≫ U.ι`.
  obtain ⟨e₁, he₁, h₁⟩ := exists_unit_factor (ι ∣_ U) U.ι ((ι ⁻¹ᵁ U).ι ≫ ι)
    (morphismRestrict_ι ι U) N
  obtain ⟨e₂, he₂, h₂⟩ := exists_unit_factor (ι ⁻¹ᵁ U).ι ι ((ι ⁻¹ᵁ U).ι ≫ ι) rfl N
  have hsq := h₂.symm.trans h₁
  haveI := he₁
  haveI := he₂
  -- The right-hand side, restricted to `U`, is an epimorphism.
  haveI : Epi ((η (ι ∣_ U)).app ((Scheme.Modules.pullback U.ι).obj N)) :=
    unit_app_epi_of_iso (ι ∣_ U)
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N).symm ≪≫ e)
  haveI := restrict_unit_open_isIso U N
  haveI := restrict_pushforward_epi U ((η (ι ∣_ U)).app ((Scheme.Modules.pullback U.ι).obj N))
  -- The left-hand side is the restricted unit of `ι` followed by an isomorphism `k`.
  haveI := restrict_pushforward_unit_isIso U ι ((Scheme.Modules.pullback ι).obj N)
  let k := (Scheme.Modules.restrictFunctor U.ι).map
    ((Scheme.Modules.pushforward ι).map
      ((η (ι ⁻¹ᵁ U).ι).app ((Scheme.Modules.pullback ι).obj N)) ≫ e₂)
  haveI : IsIso k := by
    change IsIso ((Scheme.Modules.restrictFunctor U.ι).map _)
    rw [Functor.map_comp]
    infer_instance
  haveI : Epi ((Scheme.Modules.restrictFunctor U.ι).map ((η ι).app N) ≫ k) := by
    change Epi ((Scheme.Modules.restrictFunctor U.ι).map ((η ι).app N) ≫
      (Scheme.Modules.restrictFunctor U.ι).map _)
    rw [← Functor.map_comp, hsq]
    simp only [Functor.map_comp]
    infer_instance
  have hfac : (Scheme.Modules.restrictFunctor U.ι).map ((η ι).app N) =
      ((Scheme.Modules.restrictFunctor U.ι).map ((η ι).app N) ≫ k) ≫ inv k := by
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hfac]
  infer_instance

end Restriction

/-- **CUBE-H2 (a). Restriction to a closed subscheme is an epimorphism.** For a closed immersion
`ι : D ⟶ X` and an `𝒪_X`-module `N` that is locally isomorphic to `𝒪_X`, the unit
`N ⟶ ι_* ι^* N` of the actual pullback/pushforward adjunction is an epimorphism. -/
theorem closedImmersion_unit_epi {X D : Scheme.{u}} (ι : D ⟶ X) [IsClosedImmersion ι]
    (N : X.Modules)
    (hN : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (N.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)) :
    Epi ((η ι).app N) := by
  apply epi_of_epi_restrict
  intro x
  obtain ⟨U, hxU, ⟨e⟩⟩ := hN x
  exact ⟨U, hxU, restrict_unit_epi U ι N e⟩

end ArithCoh.DRR.Divisor
