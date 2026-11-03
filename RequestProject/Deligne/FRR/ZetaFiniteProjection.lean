import RequestProject.Deligne.FRR.LinearNoether
import RequestProject.Deligne.FRR.IntegralKrullDim
import RequestProject.Deligne.FRR.CharacterCount

/-! # FRR Z08: linear Noether normalization with a uniform fibre bound

`faltingsZetaSubvarietyFiniteProjection_proof K` is the body of FRR's
`ArithCoh.Faltings.Zeta.FaltingsZetaSubvarietyFiniteProjection K`
(`rr/FaltingsZetaFixedClassSubvariety.lean`), verbatim and for every field `K`. FRR closes its
Prop by `exact ArithCoh.Deligne.FRR.faltingsZetaSubvarietyFiniteProjection_proof K`.

Infinite `K` (`finiteProjection_of_infinite`): `linearNoether_exists` gives linear forms
`ℓ₁,…,ℓ_k` that are algebraically independent in `A = K[X]/I`, with `A` integral, hence finite
(say `δ` generators), over `S = K[ℓ]`. Going up gives `k ≤ dim A = m`. A fibre of
`x ↦ (ℓⱼ(x))ⱼ` on `V(I)(K)` is a family of distinct characters `A → K` that agree on `S`,
so it has at most `δ` points (`card_le_of_agree_on_subalgebra`). Then pad `Kᵏ ↪ Kᵐ`.
-/

set_option autoImplicit false
noncomputable section

open MvPolynomial

namespace ArithCoh.Deligne.FRR

/-- A set all of whose finite subsets have at most `δ` elements is finite with `ncard ≤ δ`. -/
theorem finite_ncard_le_of_finset_card_le {α : Type*} (s : Set α) (δ : ℕ)
    (h : ∀ t : Finset α, (t : Set α) ⊆ s → t.card ≤ δ) : s.Finite ∧ s.ncard ≤ δ := by
  have hs : s.Finite := by
    by_contra hinf
    obtain ⟨t, hts, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (δ + 1)
    have := h t hts
    omega
  refine ⟨hs, ?_⟩
  rw [Set.ncard_eq_toFinset_card s hs]
  exact h _ (by simp)

variable {K : Type*} [Field K] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K))

/-- Evaluation at a `K`-point of `V(I)`, as a character of `K[X]/I`. -/
def zeroLocusChar (x : Fin n → K) (hx : x ∈ zeroLocus K I) :
    (MvPolynomial (Fin n) K ⧸ I) →ₐ[K] K :=
  Ideal.Quotient.liftₐ I (aeval x) (fun p hp => hx p hp)

theorem zeroLocusChar_mk (x : Fin n → K) (hx : x ∈ zeroLocus K I) (p : MvPolynomial (Fin n) K) :
    zeroLocusChar I x hx (Ideal.Quotient.mk I p) = aeval x p := by
  simp [zeroLocusChar, Ideal.Quotient.liftₐ_apply]

theorem zeroLocusChar_lin (x : Fin n → K) (hx : x ∈ zeroLocus K I) (c : Fin n → K) :
    zeroLocusChar I x hx
        (Fintype.linearCombination K (fun i => Ideal.Quotient.mk I (X i)) c) =
      ∑ i, c i * x i := by
  rw [Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, zeroLocusChar_mk, aeval_X, smul_eq_mul]

theorem zeroLocusChar_injective (x x' : Fin n → K) (hx : x ∈ zeroLocus K I)
    (hx' : x' ∈ zeroLocus K I) (h : zeroLocusChar I x hx = zeroLocusChar I x' hx') : x = x' := by
  funext i
  have := congrArg (fun χ => χ (Ideal.Quotient.mk I (X i))) h
  simpa [zeroLocusChar_mk] using this

/-- Zero-padding `Kᵏ → Kᵐ` for `k ≤ m`. -/
def padLin (K : Type*) [Field K] (k m : ℕ) : (Fin k → K) →ₗ[K] (Fin m → K) :=
  LinearMap.pi fun j : Fin m =>
    if h : (j : ℕ) < k then LinearMap.proj (R := K) (φ := fun _ : Fin k => K) ⟨j, h⟩ else 0

theorem padLin_injective (K : Type*) [Field K] {k m : ℕ} (hk : k ≤ m) :
    Function.Injective (padLin K k m) := by
  intro y y' h
  funext l
  have := congrFun h (Fin.castLE hk l)
  simpa [padLin, l.2] using this

/-- **Linear Noether normalization with a uniform fibre bound**, infinite field case. -/
theorem finiteProjection_of_infinite [Infinite K] (m : ℕ)
    (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ I) = (m : WithBot ℕ∞)) :
    ∃ (π : (Fin n → K) →ₗ[K] (Fin m → K)) (δ : ℕ), ∀ y : Fin m → K,
      ({x | x ∈ zeroLocus K I ∧ π x = y} : Set (Fin n → K)).Finite ∧
      ({x | x ∈ zeroLocus K I ∧ π x = y} : Set (Fin n → K)).ncard ≤ δ := by
  classical
  set A := MvPolynomial (Fin n) K ⧸ I
  haveI : Nontrivial A := by
    by_contra hA
    rw [not_nontrivial_iff_subsingleton] at hA
    rw [ringKrullDim_eq_bot_of_subsingleton] at hdim
    exact WithBot.bot_ne_coe hdim
  set g : Fin n → A := fun i => Ideal.Quotient.mk I (X i)
  set L : (Fin n → K) →ₗ[K] A := Fintype.linearCombination K g
  have htop : Algebra.adjoin K (Set.range fun i => L (Pi.single i 1)) = ⊤ := by
    have hg : (fun i => L (Pi.single i 1)) = fun i => Ideal.Quotient.mkₐ K I (X i) := by
      funext i
      simp [L, g, Fintype.linearCombination_apply_single]
    rw [hg, Set.range_comp' (Ideal.Quotient.mkₐ K I) X, ← AlgHom.map_adjoin,
      MvPolynomial.adjoin_range_X, Algebra.map_top,
      (AlgHom.range_eq_top _).mpr (Ideal.Quotient.mkₐ_surjective K I)]
  have hint0 : ∀ x : A, IsIntegral (Algebra.adjoin K (Set.range fun i => L (Pi.single i 1))) x := by
    intro x
    have hx : x ∈ Algebra.adjoin K (Set.range fun i => L (Pi.single i 1)) := by
      rw [htop]; trivial
    exact isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin K _))
  obtain ⟨k, -, C', hind, hint⟩ := linearNoether_exists L n (fun i => Pi.single i 1) hint0
  set S := Algebra.adjoin K (Set.range fun j => L (C' j))
  haveI : Algebra.IsIntegral S A := ⟨hint⟩
  -- `k ≤ m`
  have hkm : k ≤ m := by
    have h1 : ringKrullDim (MvPolynomial (Fin k) K) = (k : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
        Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
    have h2 : ringKrullDim (MvPolynomial (Fin k) K) = ringKrullDim S := by
      rw [ringKrullDim_eq_of_ringEquiv (AlgEquiv.ofInjective _ hind).toRingEquiv]
      exact ringKrullDim_eq_of_ringEquiv
        (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval K _).symm).toRingEquiv
    have h3 : ringKrullDim S ≤ ringKrullDim A :=
      ringKrullDim_le_of_isIntegral_of_injective (fun a b h => Subtype.ext h)
    have h4 : (k : WithBot ℕ∞) ≤ (m : WithBot ℕ∞) := by
      rw [← h1, h2, ← hdim]; exact h3
    exact_mod_cast h4
  haveI : Algebra.FiniteType S A := Algebra.FiniteType.of_restrictScalars_finiteType K S A
  letI : Module S A := Algebra.toModule
  haveI : Module.Finite S A := Algebra.IsIntegral.finite
  obtain ⟨δ, e, he⟩ := Module.Finite.exists_fin (R := S) (M := A)
  let π0 : (Fin n → K) →ₗ[K] (Fin k → K) := Matrix.mulVecLin (Matrix.of fun j i => C' j i)
  have hπ0 : ∀ x (hx : x ∈ zeroLocus K I) j, π0 x j = zeroLocusChar I x hx (L (C' j)) := by
    intro x hx j
    rw [zeroLocusChar_lin]
    simp [π0, Matrix.mulVec, dotProduct]
  refine ⟨padLin K k m ∘ₗ π0, δ, fun y => finite_ncard_le_of_finset_card_le _ δ ?_⟩
  intro t ht
  rcases t.eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
  · simp [h0]
  have hmem : ∀ x ∈ t, x ∈ zeroLocus K I := fun x hx => (ht hx).1
  have hfib : ∀ x ∈ t, π0 x = π0 x0 := by
    intro x hx
    apply padLin_injective K hkm
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, (ht hx).2, (ht hx0).2]
  let χ : t → (A →ₐ[K] K) := fun x => zeroLocusChar I x.1 (hmem x.1 x.2)
  have hχ : Function.Injective χ := by
    intro x x' h
    exact Subtype.ext (zeroLocusChar_injective I _ _ _ _ h)
  have hagree : ∀ x : t, ∀ r ∈ S, χ x r = zeroLocusChar I x0 (hmem x0 hx0) r := by
    intro x r hr
    have hEq : Set.EqOn (χ x) (zeroLocusChar I x0 (hmem x0 hx0))
        (Set.range fun j => L (C' j)) := by
      rintro _ ⟨j, rfl⟩
      rw [← hπ0 x0 (hmem x0 hx0) j, ← hfib x.1 x.2]
      exact (hπ0 x.1 (hmem x.1 x.2) j).symm
    exact (AlgHom.eqOn_adjoin_iff.mpr hEq) hr
  have := card_le_of_agree_on_subalgebra S e he χ hχ _ hagree
  simpa using this

end ArithCoh.Deligne.FRR

namespace ArithCoh.Deligne.FRR

/-- **`FaltingsZetaSubvarietyFiniteProjection K` holds for every field `K`** (FRR Z08,
`rr/FaltingsZetaFixedClassSubvariety.lean`). The statement is the body of FRR's `def`,
verbatim. Infinite `K`: linear Noether normalization (`finiteProjection_of_infinite`).
Finite `K`: `Kⁿ` is finite, so `π = 0` and `δ = #Kⁿ` work. -/
theorem faltingsZetaSubvarietyFiniteProjection_proof (K : Type*) [Field K] :
    ∀ (n m : ℕ) (I : Ideal (MvPolynomial (Fin n) K)),
      ringKrullDim (MvPolynomial (Fin n) K ⧸ I) = (m : WithBot ℕ∞) →
      ∃ (π : (Fin n → K) →ₗ[K] (Fin m → K)) (δ : ℕ), ∀ y : Fin m → K,
        ({x | x ∈ MvPolynomial.zeroLocus K I ∧ π x = y} : Set (Fin n → K)).Finite ∧
        ({x | x ∈ MvPolynomial.zeroLocus K I ∧ π x = y} : Set (Fin n → K)).ncard ≤ δ := by
  intro n m I hdim
  rcases finite_or_infinite K with hK | hK
  · refine ⟨0, Nat.card (Fin n → K), fun y => ⟨Set.toFinite _, ?_⟩⟩
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (Set.ncard_univ _).le
  · exact finiteProjection_of_infinite I m hdim

end ArithCoh.Deligne.FRR
