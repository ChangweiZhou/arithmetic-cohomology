import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Stalk kernel of the fibre inclusion

* `pushout_ker_of_surjective`, `ker_localized_of_surjective`: kernels under ring pushout and
  localization.
* `stalkMap_ker_of_appLE`: for a closed immersion `j : F → X`, the kernel of
  `𝒪_{X,j x} → 𝒪_{F,x}` is the germ-image of the kernel on an affine chart.
* `fiberι_appLE_ker`: `ker(Γ(X,U) → Γ(X_y, U_y)) = I_y(W)·Γ(X,U)` (affine pushout of sections).
* **`fiberι_stalkMap_ker`**: `ker(𝒪_{X,x} → 𝒪_{X_y,x}) = I_y(W)·𝒪_{X,x}`.
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ArithCoh.Deligne.Noether

/-- Base change of a surjection along a ring pushout extends its kernel. -/
theorem pushout_ker_of_surjective {A B C D : CommRingCat} (f : A ⟶ B) (g : A ⟶ C)
    (i : B ⟶ D) (j : C ⟶ D) (H : IsPushout f g i j) (hg : Function.Surjective g.hom) :
    RingHom.ker i.hom = (RingHom.ker g.hom).map f.hom := by
  let J := (RingHom.ker g.hom).map f.hom
  let q : B →+* B ⧸ J := Ideal.Quotient.mk J
  have hk : RingHom.ker g.hom ≤ RingHom.ker (q.comp f.hom) := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f.hom ha)
  let k : C →+* B ⧸ J := g.hom.liftOfSurjective hg ⟨q.comp f.hom, hk⟩
  have hw : f ≫ CommRingCat.ofHom q = g ≫ CommRingCat.ofHom k := by
    ext a
    exact (g.hom.liftOfSurjective_comp_apply hg ⟨q.comp f.hom, hk⟩ a).symm
  let d : D ⟶ CommRingCat.of (B ⧸ J) := H.desc (CommRingCat.ofHom q) (CommRingCat.ofHom k) hw
  apply le_antisymm
  · intro b hb
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hq : d.hom (i.hom b) = q b :=
      ConcreteCategory.congr_hom (H.inl_desc (CommRingCat.ofHom q) (CommRingCat.ofHom k) hw) b
    change i.hom b = 0 at hb
    rw [hb, map_zero] at hq
    exact hq.symm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change i.hom (f.hom a) = 0
    have h := ConcreteCategory.congr_hom H.w a
    change g.hom a = 0 at ha
    change i.hom (f.hom a) = j.hom (g.hom a) at h
    rw [h, ha, map_zero]

/-- Localizing a surjective ring map localizes its kernel. -/
theorem ker_localized_of_surjective {R S Rₚ Sₚ : Type*} [CommRing R] [CommRing S]
    [CommRing Rₚ] [CommRing Sₚ] [Algebra R Rₚ] [Algebra S Sₚ] (M : Submonoid R)
    (N : Submonoid S) [IsLocalization M Rₚ] [IsLocalization N Sₚ] (f : R →+* S)
    (hf : Function.Surjective f) (g : Rₚ →+* Sₚ)
    (hcomm : g.comp (algebraMap R Rₚ) = (algebraMap S Sₚ).comp f)
    (hdenom : ∀ r, f r ∈ N ↔ r ∈ M) :
    RingHom.ker g = (RingHom.ker f).map (algebraMap R Rₚ) := by
  apply le_antisymm
  · rw [← IsLocalization.map_comap M Rₚ (RingHom.ker g)]
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    have hzero : algebraMap S Sₚ (f a) = 0 := by
      change g (algebraMap R Rₚ a) = 0 at ha
      exact (RingHom.congr_fun hcomm a).symm.trans ha
    obtain ⟨b, hb⟩ := (IsLocalization.map_eq_zero_iff N Sₚ (f a)).mp hzero
    obtain ⟨c, hc⟩ := hf (b : S)
    apply (IsLocalization.algebraMap_mem_map_algebraMap_iff M Rₚ (RingHom.ker f) a).mpr
    refine ⟨c, (hdenom c).mp (hc.symm ▸ b.property), ?_⟩
    change f (c * a) = 0
    rw [map_mul, hc]
    exact hb
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change g (algebraMap R Rₚ a) = 0
    change f a = 0 at ha
    have h := RingHom.congr_fun hcomm a
    simp only [RingHom.comp_apply, ha, map_zero] at h
    exact h

/-- **Stalk kernel of a closed immersion on an affine chart.** `j : F → X` a closed immersion,
`U ∋ j x` affine, `V ≤ j⁻¹U` affine with `x ∈ V` and `j.appLE U V` surjective: the kernel of
`𝒪_{X,j x} → 𝒪_{F,x}` is the germ-image of the kernel of `Γ(X,U) → Γ(F,V)`. -/
theorem stalkMap_ker_of_appLE {F X : Scheme} (j : F ⟶ X) (x : F) (U : X.Opens)
    (hU : IsAffineOpen U) (V : F.Opens) (hV : IsAffineOpen V) (hVU : V ≤ j ⁻¹ᵁ U)
    (hx : x ∈ V) (hsurj : Function.Surjective (j.appLE U V hVU).hom) :
    RingHom.ker (j.stalkMap x).hom =
      (RingHom.ker (j.appLE U V hVU).hom).map (X.presheaf.germ U (j x) (hVU hx)).hom := by
  letI := X.presheaf.algebra_section_stalk ⟨j x, hVU hx⟩
  letI := F.presheaf.algebra_section_stalk ⟨x, hx⟩
  letI := hU.isLocalization_stalk ⟨j x, hVU hx⟩
  letI := hV.isLocalization_stalk ⟨x, hx⟩
  have hp := IsAffineOpen.comap_primeIdealOf_appLE (f := j) U hU V hV hVU hx
  apply ker_localized_of_surjective (hU.primeIdealOf ⟨j x, hVU hx⟩).asIdeal.primeCompl
    (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (j.appLE U V hVU).hom hsurj
    (j.stalkMap x).hom
  · ext a
    change (j.stalkMap x).hom ((X.presheaf.germ U (j x) (hVU hx)).hom a) =
      (F.presheaf.germ V x hx).hom ((j.appLE U V hVU).hom a)
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.comp_apply,
      TopCat.Presheaf.germ_res_apply]
  · intro a
    change (j.appLE U V hVU).hom a ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal ↔
      a ∉ (hU.primeIdealOf ⟨j x, hVU hx⟩).asIdeal
    rw [← hp]
    rfl

/-- `j.appLE U V` is surjective for a closed immersion `j`, `U` affine and `V = j⁻¹U`. -/
theorem appLE_surjective_of_eq {F X : Scheme} (j : F ⟶ X) [IsClosedImmersion j] (U : X.Opens)
    (hU : IsAffineOpen U) (V : F.Opens) (hV : V = j ⁻¹ᵁ U) (hVU : V ≤ j ⁻¹ᵁ U) :
    Function.Surjective (j.appLE U V hVU).hom := by
  subst hV
  rw [← Scheme.Hom.app_eq_appLE]
  exact j.app_surjective U hU

/-- **Sections of the fibre over an affine chart.** `f : X → Y`, `κ(y) → Y` a closed immersion,
`U ≤ f⁻¹W` affine: the kernel of `Γ(X,U) → Γ(X_y, U_y)` is `I_y(W)·Γ(X,U)`, where
`I_y(W) = ker(Γ(Y,W) → κ(y))`. -/
theorem fiberι_appLE_ker {X Y : Scheme} (f : X ⟶ Y) (y : Y)
    [IsClosedImmersion (Y.fromSpecResidueField y)] (W : Y.Opens) (hW : IsAffineOpen W)
    (U : X.Opens) (hU : IsAffineOpen U) (hUW : U ≤ f ⁻¹ᵁ W) :
    RingHom.ker ((f.fiberι y).appLE U ((f.fiberι y) ⁻¹ᵁ U ⊓
        (f.fiberToSpecResidueField y) ⁻¹ᵁ ((Y.fromSpecResidueField y) ⁻¹ᵁ W))
        inf_le_left).hom =
      (RingHom.ker ((Y.fromSpecResidueField y).app W).hom).map (f.appLE W U hUW).hom := by
  have H : IsPullback (f.fiberι y) (f.fiberToSpecResidueField y) f
      (Y.fromSpecResidueField y) := IsPullback.of_hasPullback _ _
  have hUT : (Y.fromSpecResidueField y) ⁻¹ᵁ W ≤ (Y.fromSpecResidueField y) ⁻¹ᵁ W := le_rfl
  haveI := isIso_pushoutSection_of_isAffineOpen H hUT hUW rfl hW
    (hW.preimage (Y.fromSpecResidueField y)) hU
  have hP := (isIso_pushoutSection_iff H hUT hUW rfl).mp inferInstance
  rw [Scheme.Hom.app_eq_appLE]
  exact pushout_ker_of_surjective _ _ _ _ hP
    (by rw [← Scheme.Hom.app_eq_appLE]; exact (Y.fromSpecResidueField y).app_surjective W hW)

/-- The chart `U_y = j⁻¹U ⊓ (…)` of the fibre is `j⁻¹U` when `U ≤ f⁻¹W`. -/
theorem fiber_chart_eq {X Y : Scheme} (f : X ⟶ Y) (y : Y) (W : Y.Opens) (U : X.Opens)
    (hUW : U ≤ f ⁻¹ᵁ W) :
    (f.fiberι y) ⁻¹ᵁ U ⊓ (f.fiberToSpecResidueField y) ⁻¹ᵁ ((Y.fromSpecResidueField y) ⁻¹ᵁ W) =
      (f.fiberι y) ⁻¹ᵁ U := by
  refine inf_eq_left.mpr ?_
  intro z hz
  have hw : (f.fiberι y ≫ f) z = (f.fiberToSpecResidueField y ≫ Y.fromSpecResidueField y) z := by
    exact congrArg (fun g : f.fiber y ⟶ Y => g z)
      (pullback.condition : pullback.fst f (Y.fromSpecResidueField y) ≫ f = _)
  change (Y.fromSpecResidueField y) ((f.fiberToSpecResidueField y) z) ∈ W
  rw [← Scheme.Hom.comp_apply, ← hw, Scheme.Hom.comp_apply]
  exact hUW hz

/-- **Stalk bridge.** `f : X → Y`, `κ(y) → Y` a closed immersion, `x` a point of the fibre `X_y`,
`U ∋ x` affine with `U ≤ f⁻¹W`, `W` affine: the kernel of `𝒪_{X,x} → 𝒪_{X_y,x}` is
`I_y(W)·𝒪_{X,x}`. -/
theorem fiberι_stalkMap_ker {X Y : Scheme} (f : X ⟶ Y) (y : Y)
    [IsClosedImmersion (Y.fromSpecResidueField y)] (x : f.fiber y) (W : Y.Opens)
    (hW : IsAffineOpen W) (U : X.Opens) (hU : IsAffineOpen U) (hUW : U ≤ f ⁻¹ᵁ W)
    (hxU : f.fiberι y x ∈ U) :
    RingHom.ker ((f.fiberι y).stalkMap x).hom =
      (RingHom.ker ((Y.fromSpecResidueField y).app W).hom).map
        ((X.presheaf.germ U (f.fiberι y x) hxU).hom.comp (f.appLE W U hUW).hom) := by
  haveI : IsClosedImmersion (f.fiberι y) := by
    change IsClosedImmersion (pullback.fst _ _); infer_instance
  have hE := fiber_chart_eq f y W U hUW
  have hV : IsAffineOpen ((f.fiberι y) ⁻¹ᵁ U ⊓
      (f.fiberToSpecResidueField y) ⁻¹ᵁ ((Y.fromSpecResidueField y) ⁻¹ᵁ W)) := by
    rw [hE]; exact hU.preimage (f.fiberι y)
  have hx : x ∈ (f.fiberι y) ⁻¹ᵁ U ⊓
      (f.fiberToSpecResidueField y) ⁻¹ᵁ ((Y.fromSpecResidueField y) ⁻¹ᵁ W) := by
    rw [hE]; exact hxU
  rw [stalkMap_ker_of_appLE (f.fiberι y) x U hU _ hV inf_le_left hx
    (appLE_surjective_of_eq (f.fiberι y) U hU _ hE inf_le_left),
    fiberι_appLE_ker f y W hW U hU hUW, Ideal.map_map]

end ArithCoh.Deligne.Noether
