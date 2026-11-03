import RequestProject.Deligne.Noether.NodeMeetUnique

/-! # N13 node geometry: the meeting number `(Y, Z) = log q_v`

* `meet_unique_of_nodeCount`: `nodeCount v = 1` ⇒ `closure Y ∩ closure Z` is one point `x`,
  with `#κ(x) = q_v`.
* **`node_meet_sum_eq_log`**: `Σ_{x ∈ Y ∩ Z} ℓ(𝒪_x/(I_Y+I_Z)) · log #κ(x) = log q_v` (the
  finite part of the consumer's `actualRRDistinctPrimeFiniteIntersection`), from the stalk
  bridge, `Y ∩ Z = {x}`, and N13-L (`node_localLength_of_odp`).
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField ArithCoh.Curves
  ArithCoh.Geom IsLocalRing

namespace ArithCoh.Deligne.Noether

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- `nodeCount = 1` forces a unique meeting point, with `#κ = q_v`. -/
theorem meet_unique_of_nodeCount [IsIntegral C.X]
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hnode : fibreNodeCount C v = 1)
    (Y Z : CodimOnePoint C) (hYZ : Y ≠ Z) (hYv : (C.f Y.1).asIdeal = v.asIdeal)
    (hZv : (C.f Z.1).asIdeal = v.asIdeal) (x₁ x₂ : C.f.fiber (fibreBasePoint v))
    (h₁Y : Y.1 ⤳ C.f.fiberι _ x₁) (h₁Z : Z.1 ⤳ C.f.fiberι _ x₁)
    (h₂Y : Y.1 ⤳ C.f.fiberι _ x₂) (h₂Z : Z.1 ⤳ C.f.fiberι _ x₂) :
    x₁ = x₂ ∧ Nat.card (C.X.presheaf.stalk (C.f.fiberι _ x₁) ⧸
        maximalIdeal (C.X.presheaf.stalk (C.f.fiberι _ x₁))) = Nat.card (𝓞 K ⧸ v.asIdeal) := by
  classical
  set g : C.f.fiber (fibreBasePoint v) → ℕ := fun x => Nat.log (Nat.card (𝓞 K ⧸ v.asIdeal))
    (Nat.card ((C.f.fiber (fibreBasePoint v)).residueField x)) with hg
  have hnode' : ∑ᶠ x ∈ fibreSingularSet C v, g x = 1 := hnode
  have hfin : (fibreSingularSet C v ∩ Function.support g).Finite := by
    by_contra h
    rw [finsum_mem_eq_zero_of_infinite h] at hnode'
    exact zero_ne_one hnode'
  rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum g hfin] at hnode'
  obtain ⟨d₁, hd₁, hc₁, hl₁⟩ := meet_residue_log C hdim v Y Z hYZ hYv x₁ h₁Y h₁Z
  obtain ⟨d₂, hd₂, -, hl₂⟩ := meet_residue_log C hdim v Y Z hYZ hYv x₂ h₂Y h₂Z
  replace hl₁ : g x₁ = d₁ := hl₁
  replace hl₂ : g x₂ = d₂ := hl₂
  have hm : ∀ (x : C.f.fiber (fibreBasePoint v)) (d : ℕ), Y.1 ⤳ C.f.fiberι _ x →
      Z.1 ⤳ C.f.fiberι _ x → 1 ≤ d → g x = d → x ∈ hfin.toFinset := by
    intro x d hY hZ hd hgx
    rw [Set.Finite.mem_toFinset]
    exact ⟨meet_mem_fibreSingularSet C hdim v Y Z hYZ hYv hZv x hY hZ,
      by rw [Function.mem_support, hgx]; omega⟩
  have hm₁ := hm x₁ d₁ h₁Y h₁Z hd₁ hl₁
  have hm₂ := hm x₂ d₂ h₂Y h₂Z hd₂ hl₂
  have hle₁ : g x₁ ≤ 1 := hnode' ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm₁
  refine ⟨?_, ?_⟩
  · by_contra hne
    have hsub : ({x₁, x₂} : Finset _) ⊆ hfin.toFinset := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hm₁
      · rw [Finset.mem_singleton.mp hy]; exact hm₂
    have h2 := Finset.sum_le_sum_of_subset (f := g) hsub
    rw [Finset.sum_pair hne, hnode', hl₁, hl₂] at h2
    omega
  · rw [hc₁]
    have : d₁ = 1 := by omega
    rw [this, pow_one]

/-- **N13 node geometry, the meeting number.** `C.X` integral, regular, stalk dims `≤ 2`,
generic fibre geometrically irreducible; height-one primes of the stalks principal; the singular
points of `X_v` are ordinary double points; `nodeCount v = 1`; `Y ≠ Z` are all the components
over `v`. Then for any finite `supp = closure Y ∩ closure Z` and any chart choice,
`Σ_{x ∈ supp} ℓ(𝒪_x/(I_Y + I_Z)) · log #κ(x) = log q_v`. -/
theorem node_meet_sum_eq_log [IsIntegral C.X]
    (hreg : ∀ y : C.X, ((maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    [GeometricallyIrreducible
      (pullback.snd C.f (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))))]
    (hprinc : ∀ (y : C.X) (P : Ideal (C.X.presheaf.stalk y)) [P.IsPrime], P.height = 1 →
      P.IsPrincipal)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hodp : ∀ x ∈ fibreSingularSet C v,
      OrdinaryDoublePointLocal ((C.f.fiber (fibreBasePoint v)).presheaf.stalk x))
    (hnode : fibreNodeCount C v = 1) (Y Z : CodimOnePoint C) (hYZ : Y ≠ Z)
    (hS : ∀ c : CodimOnePoint C, (C.f c.1).asIdeal = v.asIdeal ↔ c = Y ∨ c = Z)
    (supp : Finset C.X) (hsupp : (supp : Set C.X) = closure {Y.1} ∩ closure {Z.1})
    (chart : ∀ x : C.X, {U : C.X.affineOpens // x ∈ U.1}) :
    ∑ x ∈ supp, meetTerm C chart Y.1 Z.1 x = Real.log (Nat.card (𝓞 K ⧸ v.asIdeal)) := by
  haveI := curve_isLocallyNoetherian C
  have hYZ' : Y.1 ≠ Z.1 := fun h => hYZ (Subtype.ext h)
  have hYv := (hS Y).mpr (Or.inl rfl)
  have hZv := (hS Z).mpr (Or.inr rfl)
  obtain ⟨x0, hx0Y, hx0Z⟩ := meet_nonempty C v Y Z hS
  obtain ⟨-, x0', rfl⟩ := meet_fibre_point C v Y hYv x0 (specializes_iff_mem_closure.mpr hx0Y)
  have hY0 : Y.1 ⤳ C.f.fiberι _ x0' := specializes_iff_mem_closure.mpr hx0Y
  have hZ0 : Z.1 ⤳ C.f.fiberι _ x0' := specializes_iff_mem_closure.mpr hx0Z
  obtain ⟨-, hcard⟩ := meet_unique_of_nodeCount C hdim v hnode Y Z hYZ hYv hZv x0' x0'
    hY0 hZ0 hY0 hZ0
  have hsupp' : supp = {C.f.fiberι _ x0'} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · rw [← Finset.mem_coe, hsupp]; exact ⟨hx0Y, hx0Z⟩
    · intro x hx
      rw [← Finset.mem_coe, hsupp] at hx
      obtain ⟨-, x', rfl⟩ := meet_fibre_point C v Y hYv x (specializes_iff_mem_closure.mpr hx.1)
      rw [(meet_unique_of_nodeCount C hdim v hnode Y Z hYZ hYv hZv x' x0'
        (specializes_iff_mem_closure.mpr hx.1) (specializes_iff_mem_closure.mpr hx.2)
        hY0 hZ0).1]
  rw [hsupp', Finset.sum_singleton]
  -- the local length at the node is 1 (N13-L)
  set x := C.f.fiberι _ x0' with hx
  obtain ⟨hdim2, -⟩ := meet_dim_two_isClosed C hdim x Y.1 Z.1 hY0 hZ0 hYZ' Y.2 Z.2
  have hreg2 : (maximalIdeal (C.X.presheaf.stalk x)).spanFinrank = 2 := by
    have h := hreg x
    rw [hdim2] at h
    exact_mod_cast h
  haveI := v.isMaximal
  have hlt : v.asIdeal ^ 2 < v.asIdeal :=
    Ideal.pow_lt_self v.asIdeal v.ne_bot (Ideal.IsMaximal.ne_top ‹_›) 2 le_rfl
  obtain ⟨ϖ, hϖ, hϖ2⟩ := SetLike.exists_of_lt hlt
  obtain ⟨hsurj, hker⟩ := fiber_stalk_bridge C.f (fibreBasePoint v) v.isMaximal x0' ϖ hϖ hϖ2
  obtain ⟨hPp, hPh⟩ := closureIdealAt_prime_height (chart x).1 x (chart x).2 Y.1 hY0 Y.2
  obtain ⟨hQp, hQh⟩ := closureIdealAt_prime_height (chart x).1 x (chart x).2 Z.1 hZ0 Z.2
  have hPQ := closureIdealAt_ne (chart x).1 x (chart x).2 Y.1 Z.1 hY0 hZ0 hYZ'
  have hπP := nodePi_mem C (chart x).1 x (chart x).2 Y.1 hY0 ϖ (by rw [hYv]; exact hϖ)
  have hπQ := nodePi_mem C (chart x).1 x (chart x).2 Z.1 hZ0 ϖ (by rw [hZv]; exact hϖ)
  have hgP := (hprinc x _ hPh).span_singleton_generator
  have hgQ := (hprinc x _ hQh).span_singleton_generator
  have hsing := meet_mem_fibreSingularSet C hdim v Y Z hYZ hYv hZv x0' hY0 hZ0
  obtain ⟨-, hlen, -⟩ := node_localLength_of_odp hreg2 hdim2 _ hsurj (nodePi C x ϖ) hker
    (hodp x0' hsing) _ _ hPh hQh hPQ hπP hπQ _ _ hgP.symm hgQ.symm
  rw [meetTerm, hlen, hcard]
  simp

end ArithCoh.Deligne.Noether
