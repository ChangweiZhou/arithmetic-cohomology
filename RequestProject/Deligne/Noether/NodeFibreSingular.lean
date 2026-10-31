import RequestProject.Deligne.Noether.NodeMeetPoint
import RequestProject.Deligne.Noether.NodeODPBranches

/-! # Singular points of the fibre at meeting points

* `fibreBasePoint`, `fibreSingularSet`, `fibreNodeCount`: verbatim the consumer's
  `faltingsNoetherBasePoint`, `faltingsNoetherFibreSingularSet`, `faltingsNoetherNodeCount`.
* **`meet_mem_fibreSingularSet`**: a fibre point lying on two distinct components `Y, Z` over `v`
  is a singular closed point of `X_v` (stalk bridge `fiber_stalk_bridge` +
  `not_regular_of_two_primes`).
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField ArithCoh.Curves
  ArithCoh.Geom IsLocalRing

namespace ArithCoh.Deligne.Noether

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- The closed point `v` of `Spec 𝓞_K` (verbatim the consumer's `faltingsNoetherBasePoint`). -/
def fibreBasePoint (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Spec (CommRingCat.of (𝓞 K)) :=
  (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 K))

/-- The singular closed points of the fibre `X_v` (verbatim the consumer's
`faltingsNoetherFibreSingularSet`). -/
def fibreSingularSet (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Set (C.f.fiber (fibreBasePoint v)) :=
  {x | IsClosed ({x} : Set (C.f.fiber (fibreBasePoint v))) ∧
    ((maximalIdeal ((C.f.fiber (fibreBasePoint v)).presheaf.stalk x)).spanFinrank :
          WithBot ℕ∞) ≠
      ringKrullDim ((C.f.fiber (fibreBasePoint v)).presheaf.stalk x)}

/-- The geometric node count (verbatim the consumer's `faltingsNoetherNodeCount`). -/
def fibreNodeCount (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : ℕ :=
  ∑ᶠ x ∈ fibreSingularSet C v,
    Nat.log (Nat.card (𝓞 K ⧸ v.asIdeal))
      (Nat.card ((C.f.fiber (fibreBasePoint v)).residueField x))

/-- **A point on two components of `X_v` is a singular point of `X_v`.** -/
theorem meet_mem_fibreSingularSet [IsIntegral C.X]
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (Y Z : CodimOnePoint C) (hYZ : Y ≠ Z)
    (hYv : (C.f Y.1).asIdeal = v.asIdeal) (hZv : (C.f Z.1).asIdeal = v.asIdeal)
    (x : C.f.fiber (fibreBasePoint v)) (hYx : Y.1 ⤳ C.f.fiberι _ x)
    (hZx : Z.1 ⤳ C.f.fiberι _ x) : x ∈ fibreSingularSet C v := by
  haveI := curve_isLocallyNoetherian C
  have hYZ' : Y.1 ≠ Z.1 := fun h => hYZ (Subtype.ext h)
  obtain ⟨-, hcl⟩ := meet_dim_two_isClosed C hdim _ Y.1 Z.1 hYx hZx hYZ' Y.2 Z.2
  refine ⟨?_, ?_⟩
  · have he : ({x} : Set (C.f.fiber (fibreBasePoint v))) = C.f.fiberι _ ⁻¹' {C.f.fiberι _ x} := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => h ▸ rfl, fun h => (C.f.fiberι _).isEmbedding.injective h⟩
    rw [he]
    exact hcl.preimage (C.f.fiberι _).continuous
  · haveI := v.isMaximal
    have hlt : v.asIdeal ^ 2 < v.asIdeal :=
      Ideal.pow_lt_self v.asIdeal v.ne_bot (Ideal.IsMaximal.ne_top ‹_›) 2 le_rfl
    obtain ⟨ϖ, hϖ, hϖ2⟩ := SetLike.exists_of_lt hlt
    have hϖ0 : ϖ ≠ 0 := by rintro rfl; exact hϖ2 (Ideal.zero_mem _)
    obtain ⟨hsurj, hker⟩ := fiber_stalk_bridge C.f (fibreBasePoint v) v.isMaximal x ϖ hϖ hϖ2
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset
      (show C.f.fiberι _ x ∈ (⊤ : C.X.Opens) from trivial)
    let U : {U : C.X.affineOpens // C.f.fiberι _ x ∈ U.1} := ⟨⟨V, hV⟩, hxV⟩
    obtain ⟨hPp, hPh⟩ := closureIdealAt_prime_height U.1 _ U.2 Y.1 hYx Y.2
    obtain ⟨hQp, hQh⟩ := closureIdealAt_prime_height U.1 _ U.2 Z.1 hZx Z.2
    exact not_regular_of_two_primes (hdim _) _ hsurj (nodePi C _ ϖ)
      (nodePi_ne_zero C _ ϖ hϖ0) hker _ _ hPh hQh
      (closureIdealAt_ne U.1 _ U.2 Y.1 Z.1 hYx hZx hYZ')
      (nodePi_mem C U.1 _ U.2 Y.1 hYx ϖ (by rw [hYv]; exact hϖ))
      (nodePi_mem C U.1 _ U.2 Z.1 hZx ϖ (by rw [hZv]; exact hϖ))

end ArithCoh.Deligne.Noether
