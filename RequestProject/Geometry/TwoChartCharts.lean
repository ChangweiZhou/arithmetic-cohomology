module

public import RequestProject.Geometry.TwoChartMorphisms
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Topology.Sheaves.CommRingCat

/-!
# Chart trivialisations of two-chart sheaves, and the trivial gluing

* `twoChartSecLeft`, `twoChartSecRight` : for a unit transition `u`, the sections over any open
  `W ⊆ U` (resp. `W ⊆ V`) are free of rank one: `Γ(W, L) ≃ Γ(W, 𝒪_X)` via the frame `e_U`
  (resp. `e_V`);
* `twoChartRestrictIsoLeft`, `twoChartRestrictIsoRight` : the actual restricted sheaves
  `L|_U` and `L|_V` (Mathlib's `Scheme.Modules.restrict` along the open immersions `U.ι`, `V.ι`)
  are isomorphic to the structure sheaves `𝒪_U`, `𝒪_V` (free of rank one);
* `twoChartOneIso` : for `U ⊔ V = ⊤`, the gluing with transition `1` is `𝒪_X`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.Geom

universe u

variable {X : Scheme.{u}} {U V : X.Opens}

section Charts

variable (u : Γ(X, U ⊓ V)ˣ)

/-- **Sections over an open inside `U` are free of rank one** (frame `e_U`): `s = a e_U ↦ a`. -/
def twoChartSecLeft {W : X.Opens} (hW : W ≤ U) :
    TwoChartSec U V (u : Γ(X, U ⊓ V)) W ≃ₗ[Γ(X, W)] Γ(X, W) where
  toFun s := resO (le_inf le_rfl hW) s.1.1
  invFun c := ⟨(resO inf_le_left c,
      resO (inf_le_inf_right V hW) (↑u⁻¹ : Γ(X, U ⊓ V)) * resO inf_le_left c), by
    show resO _ (resO _ c) = resO _ (u : Γ(X, U ⊓ V)) * resO _ (resO _ (↑u⁻¹ : Γ(X, U ⊓ V)) *
      resO _ c)
    simp only [map_mul, resO_resO]
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]⟩
  map_add' s t := map_add _ _ _
  map_smul' r s := by
    change resO _ (resO _ r * s.1.1) = r * resO _ s.1.1
    simp only [map_mul, resO_resO, resO_refl]
  left_inv s := by
    refine TwoChartSec.ext' ?_ ?_
    · change resO _ (resO _ s.1.1) = s.1.1
      simp only [resO_resO, resO_refl]
    · change resO _ (↑u⁻¹ : Γ(X, U ⊓ V)) * resO _ (resO _ s.1.1) = s.1.2
      apply resO_injective (twoChart_le₂ U V W) (le_inf inf_le_left (le_inf
        (inf_le_left.trans hW) inf_le_right))
      have hc := s.compat
      simp only [map_mul, resO_resO] at hc ⊢
      rw [hc, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  right_inv c := by
    change resO _ (resO _ c) = c
    simp only [resO_resO, resO_refl]

@[simp] lemma twoChartSecLeft_apply {W : X.Opens} (hW : W ≤ U)
    (s : TwoChartSec U V (u : Γ(X, U ⊓ V)) W) :
    twoChartSecLeft u hW s = resO (le_inf le_rfl hW) s.1.1 := rfl

/-- **Sections over an open inside `V` are free of rank one** (frame `e_V`): `s = b e_V ↦ b`. -/
def twoChartSecRight {W : X.Opens} (hW : W ≤ V) :
    TwoChartSec U V (u : Γ(X, U ⊓ V)) W ≃ₗ[Γ(X, W)] Γ(X, W) where
  toFun s := resO (le_inf le_rfl hW) s.1.2
  invFun c := ⟨(resO (le_inf inf_le_right (inf_le_left.trans hW)) (u : Γ(X, U ⊓ V)) *
      resO inf_le_left c, resO inf_le_left c), by
    show resO _ (resO _ (u : Γ(X, U ⊓ V)) * resO _ c) = resO _ (u : Γ(X, U ⊓ V)) *
      resO _ (resO _ c)
    simp only [map_mul, resO_resO]⟩
  map_add' s t := map_add _ _ _
  map_smul' r s := by
    change resO _ (resO _ r * s.1.2) = r * resO _ s.1.2
    simp only [map_mul, resO_resO, resO_refl]
  left_inv s := by
    refine TwoChartSec.ext' ?_ ?_
    · change resO _ (u : Γ(X, U ⊓ V)) * resO _ (resO _ s.1.2) = s.1.1
      apply resO_injective (twoChart_le₁ U V W) (le_inf inf_le_left (le_inf
        inf_le_right (inf_le_left.trans hW)))
      have hc := s.compat
      simp only [map_mul, resO_resO] at hc ⊢
      rw [hc]
    · change resO _ (resO _ s.1.2) = s.1.2
      simp only [resO_resO, resO_refl]
  right_inv c := by
    change resO _ (resO _ c) = c
    simp only [resO_resO, resO_refl]

@[simp] lemma twoChartSecRight_apply {W : X.Opens} (hW : W ≤ V)
    (s : TwoChartSec U V (u : Γ(X, U ⊓ V)) W) :
    twoChartSecRight u hW s = resO (le_inf le_rfl hW) s.1.2 := rfl

/-- Compatibility of the frame `e_U` with restriction. -/
lemma twoChartSecLeft_res {W W' : X.Opens} (hW : W ≤ U) (h : W' ≤ W)
    (s : TwoChartSec U V (u : Γ(X, U ⊓ V)) W) :
    twoChartSecLeft u (h.trans hW) (twoChartRes h s) = resO h (twoChartSecLeft u hW s) := by
  simp only [twoChartSecLeft_apply, twoChartRes_fst, resO_resO]

/-- Compatibility of the frame `e_V` with restriction. -/
lemma twoChartSecRight_res {W W' : X.Opens} (hW : W ≤ V) (h : W' ≤ W)
    (s : TwoChartSec U V (u : Γ(X, U ⊓ V)) W) :
    twoChartSecRight u (h.trans hW) (twoChartRes h s) = resO h (twoChartSecRight u hW s) := by
  simp only [twoChartSecRight_apply, twoChartRes_snd, resO_resO]

/-- **The transition on the overlap**: over an open `W ⊆ U ⊓ V`, the `e_U`-coordinate of a
section is `u` times its `e_V`-coordinate. -/
lemma twoChartSecLeft_eq_mul_right {W : X.Opens} (hW : W ≤ U ⊓ V)
    (s : TwoChartSec U V (u : Γ(X, U ⊓ V)) W) :
    twoChartSecLeft u (hW.trans inf_le_left) s =
      resO hW (u : Γ(X, U ⊓ V)) * twoChartSecRight u (hW.trans inf_le_right) s := by
  have hc := congrArg (resO (le_inf le_rfl hW : W ≤ W ⊓ (U ⊓ V))) s.compat
  simp only [map_mul, resO_resO] at hc
  simpa only [twoChartSecLeft_apply, twoChartSecRight_apply] using hc

end Charts

/-- Naturality of `appIso.hom` for an open immersion, elementwise. -/
lemma appIso_hom_res {Y Z : Scheme.{u}} (f : Y ⟶ Z) [IsOpenImmersion f] {W W' : Y.Opens}
    (i : W' ⟶ W) (c : Γ(Z, f ''ᵁ W)) :
    (f.appIso W').hom (Z.presheaf.map (f.opensFunctor.map i).op c) =
      Y.presheaf.map i.op ((f.appIso W).hom c) := by
  obtain ⟨d, rfl⟩ : ∃ d, (f.appIso W).inv d = c := ⟨(f.appIso W).hom c, by simp⟩
  have := congrArg (fun φ => φ.hom d) (f.appIso_inv_naturality i.op)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at this
  erw [← this]
  simp

section Restrict

variable (u : Γ(X, U ⊓ V)ˣ)

/-- Sections of the restriction `L|_U` over an open `W'` of `U`, trivialised by the frame `e_U`
and transported to `Γ(U, W')` by the open immersion `U.ι`. -/
def twoChartRestrictLeftApp (W' : U.toScheme.Opens) :
    Γ((twoChartModule U V (u : Γ(X, U ⊓ V))).restrict U.ι, W') ≃ₗ[Γ(U.toScheme, W')]
      Γ(U.toScheme, W') where
  toFun s := (U.ι.appIso W').hom (twoChartSecLeft u (U.ι_image_le W') s)
  invFun c := (twoChartSecLeft u (U.ι_image_le W')).symm ((U.ι.appIso W').inv c)
  map_add' s t := by
    rw [map_add, map_add]
  map_smul' r s := by
    change (U.ι.appIso W').hom (twoChartSecLeft u _ (((U.ι.appIso W').inv r : Γ(X, U.ι ''ᵁ W')) •
      (show TwoChartSec U V (u : Γ(X, U ⊓ V)) (U.ι ''ᵁ W') from s))) =
      r * (U.ι.appIso W').hom (twoChartSecLeft u _ s)
    rw [map_smul, smul_eq_mul, map_mul, Iso.inv_hom_id_apply]
  left_inv s := by
    simp only [Iso.hom_inv_id_apply, LinearEquiv.symm_apply_apply]
  right_inv c := by
    simp only [LinearEquiv.apply_symm_apply, Iso.inv_hom_id_apply]

/-- Sections of the restriction `L|_V`, trivialised by the frame `e_V`. -/
def twoChartRestrictRightApp (W' : V.toScheme.Opens) :
    Γ((twoChartModule U V (u : Γ(X, U ⊓ V))).restrict V.ι, W') ≃ₗ[Γ(V.toScheme, W')]
      Γ(V.toScheme, W') where
  toFun s := (V.ι.appIso W').hom (twoChartSecRight u (V.ι_image_le W') s)
  invFun c := (twoChartSecRight u (V.ι_image_le W')).symm ((V.ι.appIso W').inv c)
  map_add' s t := by
    rw [map_add, map_add]
  map_smul' r s := by
    change (V.ι.appIso W').hom (twoChartSecRight u _ (((V.ι.appIso W').inv r : Γ(X, V.ι ''ᵁ W')) •
      (show TwoChartSec U V (u : Γ(X, U ⊓ V)) (V.ι ''ᵁ W') from s))) =
      r * (V.ι.appIso W').hom (twoChartSecRight u _ s)
    rw [map_smul, smul_eq_mul, map_mul, Iso.inv_hom_id_apply]
  left_inv s := by
    simp only [Iso.hom_inv_id_apply, LinearEquiv.symm_apply_apply]
  right_inv c := by
    simp only [LinearEquiv.apply_symm_apply, Iso.inv_hom_id_apply]

/-- **(T1, general form)** The restriction of the glued sheaf to `U` (Mathlib's restriction of
`𝒪_X`-modules along the open immersion `U.ι : U ⟶ X`) is free of rank one:
`L|_U ≅ 𝒪_U`. -/
def twoChartRestrictIsoLeft :
    (twoChartModule U V (u : Γ(X, U ⊓ V))).restrict U.ι ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W' => (twoChartRestrictLeftApp u W'.unop).toModuleIso)
      (by
        intro W₁ W₂ f
        ext s
        change (U.ι.appIso W₂.unop).hom (twoChartSecLeft u _
            (twoChartRes (U.ι.opensFunctor.map f.unop).le s)) =
          U.toScheme.presheaf.map f ((U.ι.appIso W₁.unop).hom (twoChartSecLeft u _ s))
        rw [twoChartSecLeft_res]
        exact appIso_hom_res U.ι f.unop _))

/-- **(T2, general form)** `L|_V ≅ 𝒪_V`. -/
def twoChartRestrictIsoRight :
    (twoChartModule U V (u : Γ(X, U ⊓ V))).restrict V.ι ≅
      SheafOfModules.unit V.toScheme.ringCatSheaf :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W' => (twoChartRestrictRightApp u W'.unop).toModuleIso)
      (by
        intro W₁ W₂ f
        ext s
        change (V.ι.appIso W₂.unop).hom (twoChartSecRight u _
            (twoChartRes (V.ι.opensFunctor.map f.unop).le s)) =
          V.toScheme.presheaf.map f ((V.ι.appIso W₁.unop).hom (twoChartSecRight u _ s))
        rw [twoChartSecRight_res]
        exact appIso_hom_res V.ι f.unop _))

end Restrict

/-! ### The trivial gluing is the structure sheaf -/

section Trivial

variable (U V)

/-- `c ↦ (c|_{W ⊓ U}, c|_{W ⊓ V})`: a function is a section of the gluing with transition `1`. -/
def twoChartOfFun (W : X.Opens) : Γ(X, W) →ₗ[Γ(X, W)] TwoChartSec U V (1 : Γ(X, U ⊓ V)) W where
  toFun c := ⟨(resO inf_le_left c, resO inf_le_left c), by
    show resO _ (resO _ c) = resO _ (1 : Γ(X, U ⊓ V)) * resO _ (resO _ c)
    simp only [map_one, one_mul, resO_resO]⟩
  map_add' c d := TwoChartSec.ext' (map_add _ _ _) (map_add _ _ _)
  map_smul' r c := TwoChartSec.ext' (map_mul _ _ _) (map_mul _ _ _)

@[simp] lemma twoChartOfFun_fst (W : X.Opens) (c : Γ(X, W)) :
    (twoChartOfFun U V W c).1.1 = resO inf_le_left c := rfl

@[simp] lemma twoChartOfFun_snd (W : X.Opens) (c : Γ(X, W)) :
    (twoChartOfFun U V W c).1.2 = resO inf_le_left c := rfl

variable {U V}

lemma twoChartOfFun_bijective (hUV : U ⊔ V = ⊤) (W : X.Opens) :
    Function.Bijective (twoChartOfFun U V W) := by
  have hcov : W ≤ (W ⊓ U) ⊔ (W ⊓ V) := by rw [← inf_sup_left, hUV, inf_top_eq]
  constructor
  · intro c c' h
    exact X.sheaf.eq_of_locally_eq₂ (homOfLE inf_le_left : W ⊓ U ⟶ W)
      (homOfLE inf_le_left : W ⊓ V ⟶ W) hcov c c' (congrArg (fun s => s.1.1) h)
      (congrArg (fun s => s.1.2) h)
  · intro s
    have hx : resO (inf_le_left : (W ⊓ U) ⊓ (W ⊓ V) ≤ W ⊓ U) s.1.1 =
        resO (inf_le_right : (W ⊓ U) ⊓ (W ⊓ V) ≤ W ⊓ V) s.1.2 := by
      have hc := congrArg (resO (le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)) :
          (W ⊓ U) ⊓ (W ⊓ V) ≤ W ⊓ (U ⊓ V))) s.compat
      simp only [map_one, one_mul, resO_resO] at hc
      exact hc
    let x : CommRingCat.of (RingHom.eqLocus
        (RingHom.comp (X.sheaf.val.map (homOfLE inf_le_left : (W ⊓ U) ⊓ (W ⊓ V) ⟶ W ⊓ U).op).hom
          (RingHom.fst (X.sheaf.val.obj <| op (W ⊓ U)) (X.sheaf.val.obj <| op (W ⊓ V))))
        (RingHom.comp (X.sheaf.val.map (homOfLE inf_le_right : (W ⊓ U) ⊓ (W ⊓ V) ⟶ W ⊓ V).op).hom
          (RingHom.snd (X.sheaf.val.obj <| op (W ⊓ U)) (X.sheaf.val.obj <| op (W ⊓ V))))) :=
      ⟨(s.1.1, s.1.2), hx⟩
    refine ⟨resO hcov ((X.sheaf.objSupIsoProdEqLocus (W ⊓ U) (W ⊓ V)).inv x), ?_⟩
    refine TwoChartSec.ext' ?_ ?_
    · change resO _ (resO _ _) = s.1.1
      rw [resO_resO]
      exact TopCat.Sheaf.objSupIsoProdEqLocus_inv_fst X.sheaf (W ⊓ U) (W ⊓ V) x
    · change resO _ (resO _ _) = s.1.2
      rw [resO_resO]
      exact TopCat.Sheaf.objSupIsoProdEqLocus_inv_snd X.sheaf (W ⊓ U) (W ⊓ V) x

/-- **(T4, general form)** If `U ⊔ V = ⊤`, the gluing of `𝒪_U` and `𝒪_V` with transition `1`
is the structure sheaf: `twoChartModule U V 1 ≅ 𝒪_X`.  The inverse glues the two chart
components using the sheaf property of `𝒪_X`. -/
def twoChartOneIso (hUV : U ⊔ V = ⊤) :
    twoChartModule U V (1 : Γ(X, U ⊓ V)) ≅ SheafOfModules.unit X.ringCatSheaf :=
  ((SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W => (LinearEquiv.ofBijective (twoChartOfFun U V W.unop)
        (twoChartOfFun_bijective hUV W.unop)).toModuleIso)
      (by
        intro W₁ W₂ f
        refine ModuleCat.hom_ext (LinearMap.ext fun c => TwoChartSec.ext' ?_ ?_)
        · change resO _ (resO _ c) = resO _ (resO _ c)
          simp only [resO_resO]
        · change resO _ (resO _ c) = resO _ (resO _ c)
          simp only [resO_resO]))).symm

end Trivial

end ArithCoh.Geom
