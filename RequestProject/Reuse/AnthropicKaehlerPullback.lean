/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
Selected from P2M/Sol/S_AlgebraicGeometry_Scheme_Hom_exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq.lean
at 6e837e75355538c7f80bab5b956861e86c4eacc2; blob 5958b511676b7d15a0d751ae6e431281f6b39ddf.
Modified 2026-10-09: selected lines 275–397 unchanged, narrowed imports,
removed the P2M wrapper, and exposed the adjoint Kähler pullback map and
its section formula using the adjunction unit.
See Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
import RequestProject.Reuse.AnthropicKaehlerModule

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

universe u

noncomputable section

namespace AnthropicKaehlerPullback

namespace OmegaPull

section Main

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) (d : ℕ)

include hφ

lemma fac (U : Y.Opens) :
    CommRingCat.ofHom (algebraMap A B) ≫ gX.constToPresheaf.app (op (φ ⁻¹ᵁ U)) =
      gY.constToPresheaf.app (op U) ≫ φ.app U := by
  have h1 : gY.constToPresheaf.app (op U) ≫ φ.app U =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (φ ≫ gY).appLE ⊤ (φ ⁻¹ᵁ U) le_top := by
    change ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ gY.appLE ⊤ U le_top) ≫ φ.app U = _
    rw [Category.assoc, ← Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_comp_appLE]
  have h2 : CommRingCat.ofHom (algebraMap A B) ≫ gX.constToPresheaf.app (op (φ ⁻¹ᵁ U)) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))).appLE ⊤ (φ ⁻¹ᵁ U) le_top := by
    change CommRingCat.ofHom (algebraMap A B) ≫
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ gX.appLE ⊤ (φ ⁻¹ᵁ U) le_top) = _
    rw [Scheme.Hom.comp_appLE, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    rfl
  rw [h1, h2, hφ]

lemma fac_apply (U : Y.Opens) (a : A) :
    φ.app U (gY.constToPresheaf.app (op U) a) =
      gX.constToPresheaf.app (op (φ ⁻¹ᵁ U)) (algebraMap A B a) := by
  have := CategoryTheory.ConcreteCategory.congr_hom (fac gY gX φ hφ U) a
  exact this.symm

def kdMap (U : Y.Opens) :
    gY.kaehlerPresheaf.obj (op U) ⟶
      (ModuleCat.restrictScalars (φ.app U).hom).obj (gX.kaehlerPresheaf.obj (op (φ ⁻¹ᵁ U))) :=
  CommRingCat.KaehlerDifferential.map (fac gY gX φ hφ U)

abbrev unit1 (V : X.Opens) : gX.kaehlerPresheaf.obj (op V) ⟶ gX.kaehler.val.obj (op V) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app gX.kaehlerPresheaf).app (op V)

lemma unit1_apply (V : X.Opens) (x : gX.kaehlerPresheaf.obj (op V)) :
    unit1 gX V x = gX.kaehlerToSections V x := rfl

omit hφ in

def dK {C : Type u} [CommRing C] {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of C)) (V : Z.Opens) (b : Γ(Z, V)) :
    (g.kaehlerPresheaf.obj (op V) : Type u) :=
  CommRingCat.KaehlerDifferential.d (f := g.constToPresheaf.app (op V)) b

omit hφ in
lemma kp_map_dK {C : Type u} [CommRing C] {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of C))
    {V V' : Z.Opens} (i : op V ⟶ op V') (b : Γ(Z, V)) :
    g.kaehlerPresheaf.map i (dK g V b) = dK g V' (Z.presheaf.map i b) :=
  PresheafOfModules.DifferentialsConstruction.relativeDifferentials'_map_d g.constToPresheaf i b

omit hφ in

lemma kp_hom_ext {C : Type u} [CommRing C] {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of C)) (V : Z.Opens)
    {M : ModuleCat Γ(Z, V)} {α β : g.kaehlerPresheaf.obj (op V) ⟶ M}
    (h : ∀ b : Γ(Z, V), α (dK g V b) = β (dK g V b)) : α = β :=
  CommRingCat.KaehlerDifferential.ext h

omit hφ in

lemma map_unit1 {V V' : X.Opens} (j : op V ⟶ op V') (x : gX.kaehlerPresheaf.obj (op V)) :
    gX.kaehler.val.map j (unit1 gX V x) = unit1 gX V' (gX.kaehlerPresheaf.map j x) :=
  (PresheafOfModules.naturality_apply
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app gX.kaehlerPresheaf) j x).symm

omit hφ in
lemma φ_naturality_apply {U U' : Y.Opens} (i : op U ⟶ op U') (b : Γ(Y, U)) :
    X.presheaf.map ((TopologicalSpace.Opens.map φ.base).map i.unop).op (φ.app U b) =
      φ.app U' (Y.presheaf.map i b) :=
  (CategoryTheory.ConcreteCategory.congr_hom (φ.naturality i) b).symm

def k1app (U : Y.Opens) :
    gY.kaehlerPresheaf.obj (op U) ⟶ ((Scheme.Modules.pushforward φ).obj gX.kaehler).val.obj (op U) :=
  kdMap gY gX φ hφ U ≫ (ModuleCat.restrictScalars (φ.app U).hom).map (unit1 gX (φ ⁻¹ᵁ U))

lemma k1app_dK (U : Y.Opens) (b : Γ(Y, U)) :
    k1app gY gX φ hφ U (dK gY U b) = unit1 gX (φ ⁻¹ᵁ U) (dK gX (φ ⁻¹ᵁ U) (φ.app U b)) := by
  show unit1 gX (φ ⁻¹ᵁ U) (CommRingCat.KaehlerDifferential.map (fac gY gX φ hφ U)
    (CommRingCat.KaehlerDifferential.d b)) = _
  rw [CommRingCat.KaehlerDifferential.map_d]
  rfl

def k1pre : gY.kaehlerPresheaf ⟶ ((Scheme.Modules.pushforward φ).obj gX.kaehler).val where
  app U := k1app gY gX φ hφ U.unop
  naturality {U U'} i := by
    obtain ⟨U⟩ := U; obtain ⟨U'⟩ := U'
    apply kp_hom_ext gY U
    intro b
    change k1app gY gX φ hφ U' (gY.kaehlerPresheaf.map i (dK gY U b)) =
      gX.kaehler.val.map ((TopologicalSpace.Opens.map φ.base).map i.unop).op
        (k1app gY gX φ hφ U (dK gY U b))
    rw [kp_map_dK, k1app_dK, k1app_dK, map_unit1, kp_map_dK, φ_naturality_apply]

abbrev adjY := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.val)

def k1 : gY.kaehler ⟶ (Scheme.Modules.pushforward φ).obj gX.kaehler :=
  ((adjY (Y := Y)).homEquiv gY.kaehlerPresheaf ((Scheme.Modules.pushforward φ).obj gX.kaehler)).symm
    (k1pre gY gX φ hφ)

lemma k1_kaehlerToSections (U : Y.Opens) (x : gY.kaehlerPresheaf.obj (op U)) :
    (k1 gY gX φ hφ).app U (gY.kaehlerToSections U x) = (k1app gY gX φ hφ U x : Γ(gX.kaehler, φ ⁻¹ᵁ U)) := by
  have h := (adjY (Y := Y)).homEquiv_unit gY.kaehlerPresheaf ((Scheme.Modules.pushforward φ).obj gX.kaehler)
    (k1 gY gX φ hφ)
  rw [k1, Equiv.apply_symm_apply] at h

  have h' := congrArg (fun (q : gY.kaehlerPresheaf ⟶ _) => (q.app (op U)).hom x) h
  exact h'.symm

abbrev k1h (U : Y.Opens) : Γ(gY.kaehler, U) →+ Γ(gX.kaehler, φ ⁻¹ᵁ U) :=
  ((k1 gY gX φ hφ).app U).hom

lemma k1h_smul (U : Y.Opens) (r : Γ(Y, U)) (m : Γ(gY.kaehler, U)) :
    k1h gY gX φ hφ U (r • m) = (φ.app U).hom r • k1h gY gX φ hφ U m :=
  Scheme.Modules.Hom.app_smul (k1 gY gX φ hφ) r m

lemma map_k1h {U U' : Y.Opens} (i : op U ⟶ op U') (m : Γ(gY.kaehler, U)) :
    gX.kaehler.presheaf.map ((Opens.map φ.base).map i.unop).op (k1h gY gX φ hφ U m) =
      k1h gY gX φ hφ U' (gY.kaehler.presheaf.map i m) :=
  (PresheafOfModules.naturality_apply (k1 gY gX φ hφ).val i m).symm

end Main

end OmegaPull

end AnthropicKaehlerPullback

namespace AlgebraicGeometry.Scheme.Hom

open AnthropicKaehlerPullback

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))

/-- The genuine relative Kähler pullback map for a commutative square.
It is the adjoint of the sheafified ring-square differential map. -/
def kaehlerPullbackMap : (Scheme.Modules.pullback φ).obj gY.kaehler ⟶ gX.kaehler :=
  ((Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv _ _).symm
    (OmegaPull.k1 gY gX φ hφ)

lemma kaehlerPullbackMap_homEquiv :
    (Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv _ _
        (kaehlerPullbackMap gY gX φ hφ) = OmegaPull.k1 gY gX φ hφ :=
  Equiv.apply_symm_apply _ _

lemma unit_kaehlerPullbackMap :
    (Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app gY.kaehler ≫
        (Scheme.Modules.pushforward φ).map (kaehlerPullbackMap gY gX φ hφ) =
      OmegaPull.k1 gY gX φ hφ := by
  exact kaehlerPullbackMap_homEquiv gY gX φ hφ

/-- The pullback map acts on a differential represented by a local section
by the actual ring-square Kähler map. The adjunction unit supplies the section
of the pullback, so this statement needs no extra pullback-local-section helper. -/
lemma kaehlerPullbackMap_unit_kaehlerToSections
    (U : Y.Opens) (x : gY.kaehlerPresheaf.obj (op U)) :
    (kaehlerPullbackMap gY gX φ hφ).app (φ ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app gY.kaehler).app U
          (gY.kaehlerToSections U x)) =
      gX.kaehlerToSections (φ ⁻¹ᵁ U) ((OmegaPull.kdMap gY gX φ hφ U).hom x) := by
  have h := congrArg
    (fun (q : gY.kaehler ⟶ (Scheme.Modules.pushforward φ).obj gX.kaehler) =>
      q.app U (gY.kaehlerToSections U x))
    (unit_kaehlerPullbackMap gY gX φ hφ)
  exact h.trans (OmegaPull.k1_kaehlerToSections gY gX φ hφ U x)

end AlgebraicGeometry.Scheme.Hom

end

