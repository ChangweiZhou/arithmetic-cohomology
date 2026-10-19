/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The affine tilde comparison is a scoped backport of Mathlib, commit
27726143a646b39b10712b9078ce7506744777b4, Modules/Tilde.lean.
-/
module

public import RequestProject.ClosedImmersion.AffinePresentation
public import RequestProject.ClosedImmersion.AffineLocalizing
public import RequestProject.ClosedImmersion.OpenRestriction
public import Mathlib.Data.Fintype.Order
public import Mathlib.Algebra.Regular.SMul

/-! Affine quasicoherent module sheaves and their actual sections.
The constructions use Mathlib's tilde adjunction and its canonical counit. -/

@[expose] public section
set_option synthInstance.maxHeartbeats 5000
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace PrimeSpectrum

local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance (X : Scheme.{u}) (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance (X : Scheme.{u}) (V : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance


/-- Pointwise functoriality for abelian-group-valued functors. -/
lemma CategoryTheory.Functor.map_comp_apply {C : Type*} [Category C]
    (F : C ⥤ AddCommGrpCat.{u}) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) :
    F.map (f ≫ g) x = F.map g (F.map f x) := by
  rw [F.map_comp]
  rfl

namespace AlgebraicGeometry
variable {R : CommRingCat.{u}}

/-- The presentation of `M.restrict f` by restricting a presentation of `M`. -/
def Scheme.Modules.presentationRestrict {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] {M : X.Modules} (pres : M.Presentation) :
    (M.restrict f).Presentation :=
  have : PreservesColimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor f) :=
    inferInstance
  pres.map (Scheme.Modules.restrictFunctor.{u} f) (Scheme.Modules.restrictUnitIso _)

lemma Scheme.Modules.exists_isOpenCover_presentation {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] :
    ∃ (ι : Type u) (U : ι → X.Opens) (_ : ∀ i, (M.restrict (U i).ι).Presentation),
      IsOpenCover U ∧ (∀ i, IsAffineOpen (U i)) := by
  obtain ⟨⟨I, W, cov, pres⟩⟩ := SheafOfModules.IsQuasicoherent.nonempty_quasicoherentData (M := M)
  choose κ hsub heq using fun i ↦ Opens.isBasis_iff_cover.mp X.isBasis_affineOpens (W i)
  refine ⟨Σ (i : I), κ i, fun j ↦ j.2, fun i ↦ ?_, ?_, ?_⟩
  · let u := X.homOfLE (U := i.2) (V := W i.1) (by simp [heq, le_sSup])
    have : PreservesColimitsOfSize.{u, u} (restrictFunctor u) := inferInstance
    let F := (overEquiv (W i.1)).functor ⋙ restrictFunctor u
    let iso : SheafOfModules.overFunctor X.ringCatSheaf _ ⋙ F ≅ restrictFunctor
      (Scheme.Opens.ι i.2.1) := (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Scheme.Modules.overFunctorEquiv _) _ ≪≫
        (restrictFunctorComp _ _).symm ≪≫ (restrictFunctorCongr (by simp [u]))
    exact SheafOfModules.Presentation.of_isIso.{u, u, u} (iso.app M).hom <|
      (pres i.1).map F (Scheme.Modules.restrictUnitIso _)
  · rw [Opens.coversTop_iff, IsOpenCover] at cov
    rw [IsOpenCover, iSup_sigma, ← cov]
    refine iSup_congr fun i ↦ ?_
    rw [heq i, sSup_eq_iSup']
  · intro j
    exact hsub _ j.2.2

namespace QuasicoherentTilde

variable (M : (Spec R).Modules)

/-- Auxiliary structure used in the proof of `Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent`.
These are conditions d1) and d2) from [Theoreme 1.4.1, grothendieck-1971]. -/
-- TODO: Generalise this to a general scheme, replacing `f : R` by sections over a suitable set.
private structure Aux (V : (Spec R).Opens) where
  existence (f : R) (hf : basicOpen f ≤ V) (s : Γ(M, basicOpen f)) :
    ∃ (n : ℕ) (t : Γ(M, V)), M.presheaf.map (homOfLE hf).op t = f ^ n • s
  uniqueness (f : R) (hf : basicOpen f ≤ V) (t : Γ(M, V)) :
    M.presheaf.map (.op <| homOfLE hf) t = (0 : Γ(M, basicOpen f)) →
    ∃ (n : ℕ), f ^ n • t = 0

private lemma Aux.of_le {M : (Spec R).Modules} {V : (Spec R).Opens} (g : R) (hg : basicOpen g ≤ V)
    (hV : Aux M V) :
    Aux M (basicOpen g) where
  existence f hfg s := by
    obtain ⟨n, t, ht⟩ := hV.existence f (le_trans hfg hg) s
    use n, M.presheaf.map (homOfLE hg).op t
    simp [← M.presheaf.map_comp_apply, ← op_comp, homOfLE_comp, ht]
  uniqueness f hfg t ht := by
    obtain ⟨n, t', ht'⟩ := hV.existence g hg t
    obtain ⟨m, hm⟩ := hV.uniqueness _ (le_trans hfg hg) t' <| by
      rw [← homOfLE_comp hfg hg, op_comp, M.presheaf.map_comp_apply, ht', M.map_smul_Spec, ht]
      simp
    refine ⟨m, ((M.isSMulRegular_of_le_basicOpen le_rfl).pow n).right_eq_zero_of_smul ?_⟩
    simp [smul_comm, ← ht', ← M.map_smul_Spec, hm]

/-- This is the key computation for the proof of
`Scheme.Modules.isQuasicoherent_iff_isIso_fromTildeΓ`.
 [Lemme 1.4.1.1][grothendieck-1971] -/
private lemma Aux.of_eq_iSup_basicOpen {M : (Spec R).Modules} (V : (Spec R).Opens)
    {ι : Type*} [Finite ι] (g : ι → R) (hg : V = ⨆ i, basicOpen (g i))
    (h₁ : ∀ (i : ι), Aux M (basicOpen (g i))) :
    Aux M V := by
  have h₂ (i j : ι) : Aux M (basicOpen (g i * g j)) :=
    .of_le _ (basicOpen_mul_le_left _ _) (h₁ i)
  have hgle (i : ι) : basicOpen (g i) ≤ V := by rw [hg]; exact le_iSup_of_le _ le_rfl
  have hug (i : ι) (m : ℕ) :
      IsUnit (algebraMap R (Module.End R Γ(M, basicOpen (g i))) (g i ^ m)) := by
    rw [map_pow]
    exact (Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen (g i) le_rfl).pow m
  -- We show existence and uniqueness separately.
  refine ⟨fun f hf s ↦ ?_, fun f hf t hs ↦ ?_⟩
  · have hfgi (i : ι) : basicOpen (f * g i) ≤ basicOpen (g i) := basicOpen_mul_le_right f (g i)
    let s' (i : ι) : Γ(M, basicOpen (f * g i)) :=
      M.presheaf.map (homOfLE <| basicOpen_mul_le_left f (g i)).op s
    /- By `h₁`, up to a factor of `f ^ N`, the restrictions of `s` to `D(f) ∩ D(gᵢ)` lift
    to sections `tᵢ` over `D(gᵢ)`. -/
    obtain ⟨N, t, ht⟩ : ∃ (N : ℕ) (t : ∀ i, Γ(M, basicOpen (g i))),
        ∀ i, f ^ N • s' i = M.presheaf.map (homOfLE (basicOpen_mul_le_right f (g i))).op (t i) := by
      have (i : ι) : ∃ (n : ℕ) (t : Γ(M, basicOpen (g i))),
          f ^ n • s' i = M.presheaf.map (homOfLE (hfgi i)).op t := by
        obtain ⟨n, t', ht'⟩ := (h₁ i).existence (f * g i) (hfgi i) (s' i)
        rw [mul_pow, mul_smul, smul_comm] at ht'
        obtain ⟨ψ, hψ⟩ := IsUnit.exists_right_inv (hug i n)
        use n, ψ t'
        apply (M.isSMulRegular_of_le_basicOpen (basicOpen_mul_le_right f (g i))).pow n
        dsimp
        rw [← ht', ← Scheme.Modules.map_smul_Spec]
        congr 1
        exact congr($hψ t').symm
      choose n t' ht' using this
      have (i : ι) : n i ≤ ⨆ i, n i := le_ciSup (Finite.bddAbove_range _) _
      have hN (i : ι) : ⨆ i, n i = ((⨆ i, n i) - n i) + n i := by grind
      refine ⟨⨆ i, n i, fun i ↦ f ^ ((⨆ i, n i) - n i) • t' i, fun i ↦ ?_⟩
      conv_lhs => rw [hN i]
      rw [pow_add, mul_smul, ht', M.map_smul_Spec]
    /- By `h₂`, up to a factor of `f ^ K`, the restrictions of `tᵢ` and `tⱼ` to
    to `D(gᵢ) ∩ D(gⱼ)` agree. -/
    obtain ⟨K, hK⟩ : ∃ (K : ℕ), ∀ (i j : ι),
        M.presheaf.map (homOfLE (basicOpen_mul_le_left (g i) (g j))).op (f ^ K • t i) =
          M.presheaf.map (homOfLE (basicOpen_mul_le_right (g i) (g j))).op (f ^ K • t j) := by
      have (i j : ι) : ∃ (m : ℕ),
          M.presheaf.map (homOfLE (basicOpen_mul_le_left (g i) (g j))).op (f ^ m • t i) =
            M.presheaf.map (homOfLE (basicOpen_mul_le_right (g i) (g j))).op (f ^ m • t j) := by
        have := (h₂ i j).uniqueness (f * (g i * g j)) (basicOpen_mul_le_right _ _)
          (M.presheaf.map (homOfLE (basicOpen_mul_le_left (g i) (g j))).op (t i) -
            M.presheaf.map (homOfLE (basicOpen_mul_le_right (g i) (g j))).op (t j)) ?_
        · obtain ⟨m, hm⟩ := this
          use m
          apply (M.isSMulRegular_of_le_basicOpen le_rfl).pow m
          simpa [M.map_smul_Spec _ (f ^ m), ← mul_smul, ← mul_smul, ← mul_pow, ← mul_comm f,
            smul_sub, sub_eq_zero] using hm
        · have hfgigi : basicOpen (f * (g i * g j)) ≤ basicOpen (f * g i) := by
            rw [← mul_assoc]
            exact basicOpen_mul_le_left _ _
          have hfgigj : basicOpen (f * (g i * g j)) ≤ basicOpen (f * g j) := by
            rw [mul_comm (g i) (g j), ← mul_assoc]
            exact basicOpen_mul_le_left _ _
          rw [map_sub, ← M.presheaf.map_comp_apply, ← op_comp, ← M.presheaf.map_comp_apply,
            ← op_comp, homOfLE_comp, homOfLE_comp, ← homOfLE_comp hfgigi (hfgi i),
            ← homOfLE_comp hfgigj (hfgi j), op_comp, M.presheaf.map_comp_apply, ← ht i,
            M.map_smul_Spec, ← M.presheaf.map_comp_apply, ← op_comp, homOfLE_comp, op_comp,
            M.presheaf.map_comp_apply, ← ht j, M.map_smul_Spec, ← M.presheaf.map_comp_apply,
            ← op_comp, homOfLE_comp]
          simp
      choose m hm using this
      let K := ⨆ i, ⨆ j, m i j
      refine ⟨K, fun i j ↦ ?_⟩
      have : m i j ≤ K :=
        le_ciSup_of_le (Finite.bddAbove_range _) i (le_ciSup (Finite.bddAbove_range _) _)
      have : K = (K - m i j) + m i j := by lia
      rw [this, pow_add, mul_smul, mul_smul, M.map_smul_Spec, M.map_smul_Spec _ (f ^ (K - m i j)),
        hm i j]
    -- So up to a factor of `f ^ (N + K)`, the `tᵢ` glue.
    refine ⟨N + K, ?_⟩
    have := TopCat.Sheaf.existsUnique_gluing' ⟨_, M.isSheaf⟩ (fun i ↦ basicOpen (g i)) V
      (fun i ↦ homOfLE (by rw [hg]; exact le_iSup_of_le _ le_rfl)) (by simp [hg])
      (fun i ↦ f ^ K • t i) ?_
    · obtain ⟨a, ha, -⟩ := this
      use a
      refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩ (fun i ↦ basicOpen (f * g i)) _
          (fun i ↦ homOfLE (basicOpen_mul_le_left f (g i))) ?_ _ _ ?_
      · rw [left_eq_inf.mpr hf, hg, inf_iSup_eq]
        simp_rw [basicOpen_mul]
        exact le_rfl
      · intro i
        rw [← M.presheaf.map_comp_apply, ← op_comp, homOfLE_comp,
          ← homOfLE_comp (basicOpen_mul_le_right _ _) (hgle i), op_comp, M.presheaf.map_comp_apply,
          M.map_smul_Spec, ha, M.map_smul_Spec, pow_add, mul_smul, smul_comm, ht i]
    · intro i j
      have : Function.Injective (M.presheaf.map (eqToHom (basicOpen_mul (g i) (g j))).op) :=
        ConcreteCategory.injective_of_mono_of_preservesPullback _
      apply this
      dsimp [Opens.infLELeft, Opens.infLERight]
      simp_rw [← M.presheaf.map_comp_apply, ← op_comp, eqToHom_comp_homOfLE]
      exact hK i j
  · have (i : ι) : ∃ (n : ℕ), M.presheaf.map (homOfLE (hgle i)).op (f ^ n • t) = 0 := by
      have := (h₁ i).uniqueness (f * g i) (basicOpen_mul_le_right f (g i))
        (M.presheaf.map (homOfLE (hgle i)).op t) ?_
      · obtain ⟨n, hn⟩ := this
        use n
        rw [mul_pow, mul_comm, mul_smul, ← Scheme.Modules.map_smul_Spec] at hn
        exact ((M.isSMulRegular_of_le_basicOpen le_rfl).pow n).right_eq_zero_of_smul hn
      · rw [← M.presheaf.map_comp_apply, ← op_comp, homOfLE_comp,
          ← homOfLE_comp ((basicOpen_mul_le_left f (g i))) hf, op_comp, M.presheaf.map_comp_apply]
        simp [hs]
    choose n hn using this
    use ⨆ i, n i
    apply TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩ (fun i ↦ basicOpen (g i)) _
      (fun i ↦ homOfLE (by rw [hg]; exact le_iSup_of_le _ le_rfl))
    · simp [hg]
    · intro i
      have : n i ≤ ⨆ i, n i := le_ciSup (Finite.bddAbove_range _) _
      have : ⨆ i, n i = ((⨆ i, n i) - n i) + n i := by lia
      rw [this, pow_add, mul_smul, Scheme.Modules.map_smul_Spec, hn i]
      simp

private lemma isLocalizing_iff_aux (M : (Spec R).Modules) :
    IsLocalizing (modulesSpecToSheaf.obj M) ↔ Aux M ⊤ := by
  let φ (f : R) := ((modulesSpecToSheaf.obj M).val.map (basicOpen f).leTop.op).hom
  refine ⟨fun h ↦ ?_, fun h f ↦ IsLocalizedModule.Away.mk_of_addCommGroup ?_ ?_ ?_⟩
  · have hf (f : R) : IsLocalizedModule.Away f (φ f) := h f
    refine ⟨fun f hle s ↦ ?_, fun f hle s hs ↦ ?_⟩
    · obtain ⟨n, y, hy⟩ := (hf f).surj _ _ s
      use n, y, hy.symm
    · obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers f) (φ f)).mp hs
      use n, hn
  · exact Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen f le_rfl
  · intro x
    obtain ⟨n, t, ht⟩ := h.existence _ _ x
    use n, t, ht.symm
  · intro x hx
    obtain ⟨n, hn⟩ := h.uniqueness _ _ _ hx
    use n, hn

private lemma aux_basicOpen_of_aux_restrict (M : (Spec R).Modules) (g : R)
    (h : Aux (M.restrict <|
        Spec.map <| CommRingCat.ofHom <| algebraMap R <| Localization.Away g) ⊤) :
      Aux M (basicOpen g) := by
  let a : R ⟶ (CommRingCat.of (Localization.Away g)) :=
    CommRingCat.ofHom <| algebraMap R _
  set ψ : Spec (CommRingCat.of (Localization.Away g)) ⟶ Spec R := Spec.map a
  set M' : (Spec (CommRingCat.of (Localization.Away g))).Modules := M.restrict ψ
  have hrange : ψ.opensRange = basicOpen g := by
    apply SetLike.coe_injective
    exact localization_away_comap_range (Localization.Away g) g
  have heq (f : R) (hf : basicOpen f ≤ basicOpen g) :
      basicOpen f = ψ ''ᵁ basicOpen (a f) := by
    rw [← SpecMap_preimage_basicOpen, Scheme.Hom.image_preimage_eq_opensRange_inf]
    rw [hrange, inf_eq_right.mpr hf]
  have htop : basicOpen g = ψ ''ᵁ (⊤ : (Spec (CommRingCat.of (Localization.Away g))).Opens) := by
    simp only [Scheme.Hom.image_top_eq_opensRange, hrange]
  let iso : Γ(M', ⊤) ≅ Γ(M, basicOpen g) :=
    M.restrictAppIso ψ ⊤ ≪≫ M.presheaf.mapIso (eqToIso htop).op
  let e (f : R) (hf : basicOpen f ≤ basicOpen g) : Γ(M', basicOpen (a f)) ≅ Γ(M, basicOpen f) :=
    M.restrictAppIso ψ (basicOpen (a f)) ≪≫ M.presheaf.mapIso (eqToIso <| heq f hf).op
  let ρ (f : R) : op (⊤ : (Spec (CommRingCat.of (Localization.Away g))).Opens) ⟶
      op (basicOpen (a f)) := (homOfLE le_top).op
  have hres (f : R) (hf : basicOpen f ≤ basicOpen g) :
      (M'.presheaf.map (ρ f) : Γ(M', ⊤) ⟶ Γ(M', basicOpen (a f))) ≫
        ((e f hf).hom : Γ(M', basicOpen (a f)) ⟶ Γ(M, basicOpen f)) =
      iso.hom ≫ M.presheaf.map (homOfLE hf).op := by
    dsimp only [e, iso, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
    rw [← Category.assoc, Scheme.Modules.map_restrictAppIso_hom]
    simp only [Category.assoc, ← M.presheaf.map_comp]
    congr 1
  letI (V : (Spec R).Opens) : Module R Γ(M, V) :=
    inferInstanceAs (Module R ((modulesSpecToSheaf.obj M).val.obj (op V)))
  letI (V : (Spec (CommRingCat.of (Localization.Away g))).Opens) :
      Module (Localization.Away g) Γ(M', V) :=
    inferInstanceAs (Module (Localization.Away g) ((modulesSpecToSheaf.obj M').val.obj (op V)))
  have he_smul (f : R) (hf : basicOpen f ≤ basicOpen g) (r : R)
      (s : Γ(M', basicOpen (a f))) : (e f hf).hom (a r • s : Γ(M', basicOpen (a f))) =
        (r • (e f hf).hom s : Γ(M, basicOpen f)) := by
    change M.presheaf.map (eqToHom (heq f hf)).op
      ((M.restrictAppIso (Spec.map a) (basicOpen (a f))).hom (a r • s : Γ(M', basicOpen (a f)))) =
      ((r • M.presheaf.map (eqToHom (heq f hf)).op
        ((M.restrictAppIso (Spec.map a) (basicOpen (a f))).hom s)) : Γ(M, basicOpen f))
    rw [Scheme.Modules.restrictAppIso_smul_Spec, M.map_smul_Spec]
  have hiso_smul (r : R) (s : Γ(M', ⊤)) : iso.hom (a r • s : Γ(M', ⊤)) =
      (r • iso.hom s : Γ(M, basicOpen g)) := by
    change M.presheaf.map (eqToHom htop).op
      ((M.restrictAppIso (Spec.map a) ⊤).hom (a r • s : Γ(M', ⊤))) =
      (r • M.presheaf.map (eqToHom htop).op ((M.restrictAppIso (Spec.map a) ⊤).hom s) : Γ(M, basicOpen g))
    rw [Scheme.Modules.restrictAppIso_smul_Spec, M.map_smul_Spec]
  refine ⟨fun f hf s ↦ ?_, fun f hf t ht ↦ ?_⟩
  · obtain ⟨n, t, ht⟩ := h.existence (a f) le_top ((e _ hf).inv s)
    use n, iso.hom t
    have H := congrArg (fun x : Γ(M', basicOpen (a f)) ↦ (e f hf).hom x) ht
    have HS : (e f hf).hom ((a f) ^ n • (e f hf).inv s) = f ^ n • s := by
      simpa only [map_pow, Iso.inv_hom_id_apply] using
        he_smul f hf (f ^ n) ((e f hf).inv s)
    have hr := congrArg (fun k : Γ(M', ⊤) ⟶ Γ(M, basicOpen f) ↦ k t) (hres f hf)
    exact hr.symm.trans (H.trans HS)
  · have hzero : M'.presheaf.map (ρ f) (iso.inv t) = 0 := by
      apply (ConcreteCategory.bijective_of_isIso (e f hf).hom).injective
      have hr := congrArg (fun k : Γ(M', ⊤) ⟶ Γ(M, basicOpen f) ↦ k (iso.inv t)) (hres f hf)
      change (e f hf).hom (M'.presheaf.map (ρ f) (iso.inv t)) =
        M.presheaf.map (homOfLE hf).op (iso.hom (iso.inv t)) at hr
      rw [Iso.inv_hom_id_apply, ht] at hr
      simpa only [map_zero] using hr
    obtain ⟨n, hn⟩ := h.uniqueness (a f) le_top (iso.inv t) hzero
    use n
    have H := congrArg (fun x : Γ(M', ⊤) ↦ iso.hom x) hn
    have HS : iso.hom ((a f) ^ n • iso.inv t) = f ^ n • t := by
      simpa only [map_pow, Iso.inv_hom_id_apply] using hiso_smul (f ^ n) (iso.inv t)
    exact HS.symm.trans (H.trans (map_zero iso.hom.hom))

end QuasicoherentTilde

open QuasicoherentTilde in
/-- If `M` is a quasi-coherent `𝒪_{Spec R}` module, it is isomorphic to `Γ(M)^~`. -/
instance Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (M : (Spec R).Modules)
    [M.IsQuasicoherent] : IsIso M.fromTildeΓ := by
  rw [isIso_fromTildeΓ_iff_isLocalizing, isLocalizing_iff_aux]
  obtain ⟨ι, U, pres, hU, hU'⟩ := M.exists_isOpenCover_presentation
  obtain ⟨s, hs⟩ := hU.exists_finite_of_compactSpace
  choose κ hκ a ha using fun i : s ↦
    PrimeSpectrum.isBasis_basic_opens.exists_iSup_eq_of_isCompact (U i) (hU' i).isCompact
  refine Aux.of_eq_iSup_basicOpen _ (fun i : Sigma κ ↦ a _ i.2) ?_ ?_
  · rw [IsOpenCover] at hs
    rw [eq_comm, iSup_sigma, ← hs]
    exact iSup_congr fun i ↦ (ha i).symm
  · intro i
    let t := (Spec R).homOfLE (U := PrimeSpectrum.basicOpen (a _ i.2)) (V := U i.1)
      (by rw [ha]; exact le_iSup_of_le _ le_rfl)
    let iso : restrictFunctor (U i.1).ι ⋙ restrictFunctor ((basicOpenIsoSpecAway _).inv ≫ t) ≅
        restrictFunctor (Spec.map (CommRingCat.ofHom <| algebraMap _ _)) :=
      (restrictFunctorComp _ _).symm ≪≫
        restrictFunctorCongr (by simp [t, basicOpenIsoSpecAway])
    let pres := SheafOfModules.Presentation.of_isIso.{u, u, u} (iso.app M).hom <|
      presentationRestrict ((basicOpenIsoSpecAway _).inv ≫ t) (pres i.1)
    have : IsIso _ := ArithCoh.ClosedImmersion.isIso_fromTildeΓ_of_presentation (M.restrict _) pres
    rw [isIso_fromTildeΓ_iff_isLocalizing, isLocalizing_iff_aux] at this
    exact aux_basicOpen_of_aux_restrict _ _ this


/-- On an affine scheme, Mathlib quasicoherence is exactly the canonical tilde comparison. -/
theorem isQuasicoherent_iff_isIso_fromTildeΓ (M : (Spec R).Modules) :
    M.IsQuasicoherent ↔ IsIso M.fromTildeΓ := by
  refine ⟨fun h ↦ inferInstance, fun h ↦ ?_⟩
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    (asIso M.fromTildeΓ) inferInstance

/-- Actual Spec-map pushforward preserves quasicoherence. -/
theorem affine_pushforward_isQuasicoherent {S : CommRingCat.{u}} (φ : R ⟶ S)
    (M : (Spec S).Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward (Spec.map φ)).obj M).IsQuasicoherent := by
  rw [isQuasicoherent_iff_isIso_fromTildeΓ]
  exact isIso_fromTildeΓ_pushforward φ M

end AlgebraicGeometry
