module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import RequestProject.Faltings.Calculus.ClosedImmersionAffineOpenStalkKernel
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Length

/- Private unchanged donor declaration cut for the actual prime meeting. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.Faltings.Calculus

theorem ringPushout_kernel_of_surjective
    {A B C D : CommRingCat} (f : A ⟶ B) (g : A ⟶ C)
    (i : B ⟶ D) (j : C ⟶ D) (H : IsPushout f g i j)
    (hg : Function.Surjective g.hom) :
    RingHom.ker i.hom = (RingHom.ker g.hom).map f.hom := by
  let J := (RingHom.ker g.hom).map f.hom
  let q : B →+* B ⧸ J := Ideal.Quotient.mk J
  have hk : RingHom.ker g.hom ≤ RingHom.ker (q.comp f.hom) := by
    intro a ha
    change q (f.hom a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f.hom ha)
  let k : C →+* B ⧸ J := g.hom.liftOfSurjective hg ⟨q.comp f.hom, hk⟩
  have hw : f ≫ CommRingCat.ofHom q = g ≫ CommRingCat.ofHom k := by
    ext a
    exact (g.hom.liftOfSurjective_comp_apply hg ⟨q.comp f.hom, hk⟩ a).symm
  let d : D ⟶ CommRingCat.of (B ⧸ J) :=
    H.desc (CommRingCat.ofHom q) (CommRingCat.ofHom k) hw
  apply le_antisymm
  · intro b hb
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hq : d.hom (i.hom b) = q b :=
      ConcreteCategory.congr_hom (H.inl_desc (CommRingCat.ofHom q)
        (CommRingCat.ofHom k) hw) b
    change i.hom b = 0 at hb
    rw [hb, map_zero] at hq
    exact hq.symm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change i.hom (f.hom a) = 0
    have h := ConcreteCategory.congr_hom H.w a
    change g.hom a = 0 at ha
    change i.hom (f.hom a) = j.hom (g.hom a) at h
    rw [h, ha, map_zero]

theorem closedPullback_app_kernel_on_affineOpen
    {X Y S T : Scheme} {f : T ⟶ S} [IsClosedImmersion f]
    {g : Y ⟶ X} {iX : X ⟶ S} [IsAffineHom iX] {iY : Y ⟶ T}
    (H : IsPullback g iY iX f) (U : S.Opens) (hU : IsAffineOpen U) :
    RingHom.ker (g.app (iX ⁻¹ᵁ U)).hom =
      (RingHom.ker (f.app U).hom).map (iX.app U).hom := by
  have heq : g ⁻¹ᵁ (iX ⁻¹ᵁ U) = iY ⁻¹ᵁ (f ⁻¹ᵁ U) :=
    congrArg (fun φ : Y ⟶ S => φ ⁻¹ᵁ U) H.w
  have hY : g ⁻¹ᵁ (iX ⁻¹ᵁ U) =
      g ⁻¹ᵁ (iX ⁻¹ᵁ U) ⊓ iY ⁻¹ᵁ (f ⁻¹ᵁ U) :=
    (inf_eq_left.mpr heq.le).symm
  haveI := isIso_pushoutSection_of_isAffineOpen H
    (show f ⁻¹ᵁ U ≤ f ⁻¹ᵁ U from le_rfl)
    (show iX ⁻¹ᵁ U ≤ iX ⁻¹ᵁ U from le_rfl)
    hY hU (hU.preimage f) (hU.preimage iX)
  have Hs := (isIso_pushoutSection_iff H
    (show f ⁻¹ᵁ U ≤ f ⁻¹ᵁ U from le_rfl)
    (show iX ⁻¹ᵁ U ≤ iX ⁻¹ᵁ U from le_rfl) hY).mp inferInstance
  have hs : Function.Surjective (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom := by
    simpa only [Scheme.Hom.appLE_eq_app] using f.app_surjective U hU
  have hk := ringPushout_kernel_of_surjective _ _ _ _ Hs hs
  simpa only [Scheme.Hom.appLE_eq_app] using hk

theorem idealSheaf_comap_ideal_on_affinePreimage
    {X Y : Scheme} (f : X ⟶ Y) [IsAffineHom f]
    (I : Y.IdealSheafData) (U : Y.Opens) (hU : IsAffineOpen U) :
    (I.comap f).ideal ⟨f ⁻¹ᵁ U, hU.preimage f⟩ =
      (I.ideal ⟨U, hU⟩).map (f.app U).hom := by
  change (pullback.fst f I.subschemeι).ker.ideal
      ⟨f ⁻¹ᵁ U, hU.preimage f⟩ = _
  rw [Scheme.Hom.ker_apply,
    closedPullback_app_kernel_on_affineOpen (IsPullback.of_hasPullback f I.subschemeι) U hU,
    I.ker_subschemeι_app ⟨U, hU⟩]

theorem idealSheaf_comap_germ_on_affineSource
    {X Y : Scheme} [IsAffine X] (f : X ⟶ Y) [IsAffineHom f]
    (I : Y.IdealSheafData) (x : X)
    (U : Y.Opens) (hU : IsAffineOpen U) (hx : f x ∈ U) :
    ((I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩).map
        (X.presheaf.germ ⊤ x trivial).hom =
      ((I.ideal ⟨U, hU⟩).map (Y.presheaf.germ U (f x) hx).hom).map
        (f.stalkMap x).hom := by
  let V : X.affineOpens := ⟨f ⁻¹ᵁ U, hU.preimage f⟩
  have hnat : (X.presheaf.germ (f ⁻¹ᵁ U) x hx).hom.comp (f.app U).hom =
      (f.stalkMap x).hom.comp (Y.presheaf.germ U (f x) hx).hom := by
    ext a
    exact (Scheme.Hom.germ_stalkMap_apply f U x hx a).symm
  have hres : (X.presheaf.germ (f ⁻¹ᵁ U) x hx).hom.comp
      (X.presheaf.map (homOfLE (show f ⁻¹ᵁ U ≤ (⊤ : X.Opens) from le_top)).op).hom =
      (X.presheaf.germ ⊤ x trivial).hom := by
    ext a
    exact X.presheaf.germ_res_apply
      (homOfLE (show f ⁻¹ᵁ U ≤ (⊤ : X.Opens) from le_top)) x hx a
  calc
    ((I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩).map
        (X.presheaf.germ ⊤ x trivial).hom =
      ((I.comap f).ideal V).map (X.presheaf.germ (f ⁻¹ᵁ U) x hx).hom := by
        rw [← (I.comap f).map_ideal
          (U := V) (V := ⟨⊤, isAffineOpen_top X⟩)
          (show V.1 ≤ (⊤ : X.Opens) from le_top)]
        rw [Ideal.map_map]
        exact congrArg (fun φ : Γ(X, ⊤) →+* X.presheaf.stalk x =>
          ((I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩).map φ) hres.symm
    _ = ((I.ideal ⟨U, hU⟩).map (f.app U).hom).map
        (X.presheaf.germ (f ⁻¹ᵁ U) x hx).hom := by
      rw [idealSheaf_comap_ideal_on_affinePreimage f I U hU]
    _ = ((I.ideal ⟨U, hU⟩).map (Y.presheaf.germ U (f x) hx).hom).map
        (f.stalkMap x).hom := by rw [Ideal.map_map, Ideal.map_map, hnat]

theorem closedImmersion_stalkKernel_germ_at_equal_point
    {Z Y : Scheme} (i : Z ⟶ Y) [IsClosedImmersion i]
    (z : Z) (y : Y) (h : i z = y)
    (U : Y.Opens) (hU : IsAffineOpen U) (hy : y ∈ U) :
    (h ▸ RingHom.ker (i.stalkMap z).hom) =
      (i.ker.ideal ⟨U, hU⟩).map (Y.presheaf.germ U y hy).hom := by
  subst y
  exact closedImmersion_stalkMap_kernel_idealOn_affineOpen i U hU z hy

theorem closedImmersion_comap_germ_eq_stalkKernel_image
    {X Y Z : Scheme} [IsAffine X]
    (f : X ⟶ Y) [IsAffineHom f] (i : Z ⟶ Y) [IsClosedImmersion i]
    (x : X) (z : Z) (h : i z = f x) :
    ((i.ker.comap f).ideal ⟨⊤, isAffineOpen_top X⟩).map
        (X.presheaf.germ ⊤ x trivial).hom =
      (h ▸ RingHom.ker (i.stalkMap z).hom).map (f.stalkMap x).hom := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  rw [idealSheaf_comap_germ_on_affineSource f i.ker x U hU hx,
    closedImmersion_stalkKernel_germ_at_equal_point i z (f x) h U hU hx]

noncomputable def quotientKerSupEquivQuotientMap
    {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f)
    (J : Ideal A) :
    (A ⧸ (RingHom.ker f ⊔ J)) ≃+* (B ⧸ J.map f) := by
  let e : A ⧸ RingHom.ker f ≃+* B :=
    RingHom.quotientKerEquivOfSurjective hf
  have hComp :
      e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker f)) = f := by
    ext a
    exact RingHom.quotientKerEquivOfSurjective_apply_mk hf a
  have hIdeal :
      J.map f =
        (J.map (Ideal.Quotient.mk (RingHom.ker f))).map
          (e : (A ⧸ RingHom.ker f) →+* B) := by
    rw [Ideal.map_map]
    change J.map f = J.map (e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker f)))
    exact congrArg (fun g : A →+* B => J.map g) hComp.symm
  exact
    (DoubleQuot.quotQuotEquivQuotSup (RingHom.ker f) J).symm.trans
      (Ideal.quotientEquiv
        (J.map (Ideal.Quotient.mk (RingHom.ker f)))
        (J.map f) e hIdeal)

theorem originalLocallyArtinianScheme_stalk_isArtinian
    (W : Scheme) [IsLocallyArtinian W] (z : W) :
    IsArtinianRing (W.presheaf.stalk z) := by
  obtain ⟨U, hU, hz, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := z) (by simp)
  letI : Algebra Γ(W, U) (W.presheaf.stalk z) :=
    W.presheaf.algebra_section_stalk ⟨z, hz⟩
  letI : IsLocalization.AtPrime (W.presheaf.stalk z)
      (hU.primeIdealOf ⟨z, hz⟩).asIdeal :=
    hU.isLocalization_stalk ⟨z, hz⟩
  letI : IsArtinianRing Γ(W, U) :=
    IsLocallyArtinian.isArtinianRing_presheaf_obj ⟨U, hU⟩
  exact IsArtinianRing.localization_artinian
    (hU.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl
    (W.presheaf.stalk z)

end ArithCoh.Faltings.Calculus
