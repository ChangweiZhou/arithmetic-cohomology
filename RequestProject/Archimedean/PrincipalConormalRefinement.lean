import Mathlib.AlgebraicGeometry.Restrict

/-!
# Principal common refinements with the original arithmetic open cover

Given an actual affine-source morphism `j : Spec T ⟶ Z`, an actual projection
`π : Z ⟶ X`, and a covering family of opens of `X`, a principal localization
of `T` around any specified point factors through the pullback of one original
open. The actual localization map, point lift, and both pullback projections
are retained. No containment of the original `Spec T` chart is assumed.

The refined ring is `Localization.Away r`, with `r : T`. It is not identified
with `T`. Transporting any additional adjunction or evaluation data to this
further localization is a separate obligation.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v

namespace ArithCoh.Archimedean

/-- A principal localization of the specified affine source refines one member
of an original open cover. The specified point and both actual projections
to the base-changed cover and to the original cover are preserved. -/
theorem exists_principalLocalization_opens_refinement
    {T : CommRingCat.{u}} {X Z : Scheme.{u}} {ι : Type v}
    (U : ι → X.Opens) (hU : (⨆ i, U i) = ⊤)
    (j : Spec T ⟶ Z) (π : Z ⟶ X) (q : Spec T) :
    ∃ (i : ι) (r : T)
      (q' : Spec (CommRingCat.of (Localization.Away r)))
      (k : Spec (CommRingCat.of (Localization.Away r)) ⟶ pullback π (U i).ι),
      let ℓ : Spec (CommRingCat.of (Localization.Away r)) ⟶ Spec T :=
        Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away r)))
      ℓ q' = q ∧
      k ≫ pullback.fst π (U i).ι = ℓ ≫ j ∧
      (k ≫ pullback.snd π (U i).ι) ≫ (U i).ι = (ℓ ≫ j) ≫ π := by
  classical
  let h : Spec T ⟶ X := j ≫ π
  have hqU : h q ∈ ⨆ i, U i := by
    rw [hU]
    trivial
  obtain ⟨i, hqi⟩ := Opens.mem_iSup.mp hqU
  let V : (Spec T).Opens := h ⁻¹ᵁ U i
  have hqV : q ∈ V := hqi
  obtain ⟨_, ⟨r, rfl⟩, hqr, hrV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hqV V.2
  let ℓ : Spec (CommRingCat.of (Localization.Away r)) ⟶ Spec T :=
    Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away r)))
  have hℓrange : Set.range ℓ =
      (PrimeSpectrum.basicOpen r).1 := by
    change Set.range (PrimeSpectrum.comap (algebraMap T (Localization.Away r))) = _
    exact PrimeSpectrum.localization_away_comap_range (Localization.Away r) r
  have hqℓ : q ∈ Set.range ℓ := by
    rw [hℓrange]
    exact hqr
  obtain ⟨q', hq'⟩ := hqℓ
  have H : Set.range (ℓ ≫ h) ⊆ Set.range (U i).ι := by
    rw [Scheme.Opens.range_ι]
    rintro x ⟨t, rfl⟩
    have ht : ℓ t ∈ (PrimeSpectrum.basicOpen r).1 := by
      rw [← hℓrange]
      exact ⟨t, rfl⟩
    change h (ℓ t) ∈ U i
    exact hrV ht
  let a : Spec (CommRingCat.of (Localization.Away r)) ⟶ (U i).toScheme :=
    IsOpenImmersion.lift (U i).ι (ℓ ≫ h) H
  have ha : a ≫ (U i).ι = (ℓ ≫ j) ≫ π := by
    simpa only [a, h, Category.assoc] using
      IsOpenImmersion.lift_fac (U i).ι (ℓ ≫ h) H
  let k : Spec (CommRingCat.of (Localization.Away r)) ⟶
      pullback π (U i).ι :=
    pullback.lift (ℓ ≫ j) a ha.symm
  refine ⟨i, r, q', k, hq', ?_, ?_⟩
  · simp only [k, pullback.lift_fst, ℓ]
  · simpa only [k, pullback.lift_snd, ℓ] using ha

end ArithCoh.Archimedean
