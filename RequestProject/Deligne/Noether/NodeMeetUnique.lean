import RequestProject.Deligne.Noether.NodeFibreSingular

/-! # The meeting points of two components covering the fibre

* `meet_fibre_point`: specializations of a component over `v` lie over `v`, in the fibre.
* **`meet_nonempty`**: if `Y, Z` are all the components over `v`, `closure Y ∩ closure Z ≠ ∅`
  (connected fibre, N13-GI, and the cover by vertical primes, N13-CF).
* `meet_residue_log`: at a meeting point, `#κ(x) = q_v^d` and the node-count summand is `d ≥ 1`.
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField ArithCoh.Curves
  ArithCoh.Geom IsLocalRing

namespace ArithCoh.Deligne.Noether

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- A specialization of a component over `v` lies over `v` and in the image of the fibre. -/
theorem meet_fibre_point (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (Y : CodimOnePoint C)
    (hYv : (C.f Y.1).asIdeal = v.asIdeal) (x : C.X) (hYx : Y.1 ⤳ x) :
    (C.f x).asIdeal = v.asIdeal ∧ ∃ x' : C.f.fiber (fibreBasePoint v), C.f.fiberι _ x' = x := by
  have hne : (C.f Y.1).asIdeal ≠ ⊥ := by rw [hYv]; exact v.ne_bot
  have h := f_eq_of_specializes C hYx hne
  refine ⟨by rw [h, hYv], ?_⟩
  have hx : x ∈ C.f ⁻¹' {fibreBasePoint v} := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, h]
    exact PrimeSpectrum.ext hYv
  rw [← Scheme.Hom.range_fiberι] at hx
  exact hx

/-- **The two components meet** (connectedness of `X_v`, N13-GI), when they are all of `X_v`. -/
theorem meet_nonempty [IsIntegral C.X]
    [GeometricallyIrreducible
      (pullback.snd C.f (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))))]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (Y Z : CodimOnePoint C)
    (hS : ∀ c : CodimOnePoint C, (C.f c.1).asIdeal = v.asIdeal ↔ c = Y ∨ c = Z) :
    (closure {Y.1} ∩ closure {Z.1}).Nonempty := by
  let W : Bool → Set C.X := fun b => if b then closure {Y.1} else closure {Z.1}
  have hv : ∀ c : CodimOnePoint C, c = Y ∨ c = Z → (C.f c.1).asIdeal ≠ ⊥ := fun c hc => by
    rw [(hS c).mpr hc]; exact v.ne_bot
  have hsub1 : ∀ c : CodimOnePoint C, c = Y ∨ c = Z →
      closure {c.1} ⊆ C.f ⁻¹' {fibreBasePoint v} := by
    intro c hc y hy
    have h := f_eq_of_specializes C (specializes_iff_mem_closure.mpr hy) (hv c hc)
    simp only [Set.mem_preimage, Set.mem_singleton_iff, h]
    exact PrimeSpectrum.ext ((hS c).mpr hc)
  have hsub : ∀ b, W b ⊆ C.f ⁻¹' {fibreBasePoint v} := by
    intro b; cases b
    · exact hsub1 Z (Or.inr rfl)
    · exact hsub1 Y (Or.inl rfl)
  have hgen := exists_mem_generic_of_geometricallyIrreducible (K := K) C.f
  have hcov : C.f ⁻¹' {fibreBasePoint v} ⊆ ⋃ b, W b := by
    intro y hy
    have hyv : (C.f y).asIdeal = v.asIdeal := by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hy; rw [hy]; rfl
    obtain ⟨c, hc1, hcy, hfc⟩ := exists_codimOne_specializes C hgen y
      (by rw [hyv]; exact v.ne_bot)
    rcases (hS ⟨c, hc1⟩).mp (by rw [hfc, hyv]) with h | h
    · exact Set.mem_iUnion.mpr ⟨true, by
        simp only [W, if_true]; rw [← h]; exact specializes_iff_mem_closure.mp hcy⟩
    · exact Set.mem_iUnion.mpr ⟨false, by
        simp only [W]; rw [← h]; exact specializes_iff_mem_closure.mp hcy⟩
  have hne : ∀ b, (W b).Nonempty := by
    intro b; cases b
    · exact ⟨Z.1, subset_closure rfl⟩
    · exact ⟨Y.1, subset_closure rfl⟩
  have hconn := curve_fibre_isConnected C (fibreBasePoint v) v.ne_bot
  have hchain := chain_of_isPreconnected _ W (fun b => by cases b <;> exact isClosed_closure)
    hsub hne hcov hconn.isPreconnected true false
  rcases Relation.ReflTransGen.cases_tail hchain with h | ⟨c, -, hc, hcf⟩
  · exact absurd h (by decide)
  · cases c
    · exact absurd rfl hc
    · simpa [W] using hcf

/-- At a meeting point `x = j x'`: `#κ(x) = q_v^d` with `d = log_{q_v} #κ_{X_v}(x') ≥ 1`. -/
theorem meet_residue_log [IsIntegral C.X]
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (Y Z : CodimOnePoint C) (hYZ : Y ≠ Z)
    (hYv : (C.f Y.1).asIdeal = v.asIdeal) (x : C.f.fiber (fibreBasePoint v))
    (hYx : Y.1 ⤳ C.f.fiberι _ x) (hZx : Z.1 ⤳ C.f.fiberι _ x) :
    ∃ d : ℕ, 1 ≤ d ∧
      Nat.card (C.X.presheaf.stalk (C.f.fiberι _ x) ⧸
        maximalIdeal (C.X.presheaf.stalk (C.f.fiberι _ x))) = Nat.card (𝓞 K ⧸ v.asIdeal) ^ d ∧
      Nat.log (Nat.card (𝓞 K ⧸ v.asIdeal))
        (Nat.card ((C.f.fiber (fibreBasePoint v)).residueField x)) = d := by
  have hYZ' : Y.1 ≠ Z.1 := fun h => hYZ (Subtype.ext h)
  have hxv := (meet_fibre_point C v Y hYv _ hYx).1
  obtain ⟨hfin, -⟩ := residue_finite_card_ge_two C hdim _ Y.1 Z.1 hYx hZx hYZ' Y.2 Z.2
    (by rw [hxv]; exact v.ne_bot)
  obtain ⟨hq, d, hd, hcard⟩ := residue_card_eq_pow C v _ hxv hfin
  refine ⟨d, hd, hcard, ?_⟩
  have he := natCard_residue_eq_of_surjective ((C.f.fiberι _).stalkMap x).hom
    ((C.f.fiberι _).stalkMap_surjective x)
  change Nat.log _ (Nat.card ((C.f.fiber (fibreBasePoint v)).presheaf.stalk x ⧸
    maximalIdeal ((C.f.fiber (fibreBasePoint v)).presheaf.stalk x))) = d
  rw [he, hcard, Nat.log_pow hq]

end ArithCoh.Deligne.Noether
