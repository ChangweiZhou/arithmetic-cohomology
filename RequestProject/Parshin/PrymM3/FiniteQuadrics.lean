module
public import RequestProject.Parshin.PrymIndependent.Quadrics
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymM3

variable {K I : Type*} [Field K] [Fintype I]

/-- Members of a finite linear-form family lying in a specified coordinate
hyperplane. This counts indices; injectivity of the whole family is not assumed. -/
def coordinateZeroSet (forms : I → Fin 3 → K) (k : Fin 3) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => forms i k = 0)

theorem mem_coordinateZeroSet (forms : I → Fin 3 → K) (k : Fin 3) (i : I) :
    i ∈ coordinateZeroSet forms k ↔ forms i k = 0 := by
  classical
  simp [coordinateZeroSet]

/-- A finite incidence bound gives an actual fourth form with three nonzero
coordinates. No matrix rank or multiplication-map surjectivity is assumed. -/
theorem exists_all_coordinates_nonzero (forms : I → Fin 3 → K) (q : ℕ)
    (hcard : 3 * q < Fintype.card I)
    (hcount : ∀ k, (coordinateZeroSet forms k).card ≤ q) :
    ∃ i, ∀ k, forms i k ≠ 0 := by
  classical
  by_contra! hnone
  have hcover : Finset.univ ⊆
      (coordinateZeroSet forms 0 ∪ coordinateZeroSet forms 1) ∪
        coordinateZeroSet forms 2 := by
    intro i hi
    obtain ⟨k, hk⟩ := hnone i
    simp only [Finset.mem_union, mem_coordinateZeroSet]
    fin_cases k
    · exact Or.inl (Or.inl hk)
    · exact Or.inl (Or.inr hk)
    · exact Or.inr hk
  have hc := Finset.card_le_card hcover
  have hc01 := Finset.card_union_le (coordinateZeroSet forms 0)
    (coordinateZeroSet forms 1)
  have hc012 := Finset.card_union_le
    (coordinateZeroSet forms 0 ∪ coordinateZeroSet forms 1) (coordinateZeroSet forms 2)
  have h0 := hcount 0
  have h1 := hcount 1
  have h2 := hcount 2
  simp only [Finset.card_univ] at hc
  omega

/-- Products of pairs of distinct indexed forms, in `xy,xz,yz,x²,y²,z²`
coefficient order. Diagonal pairs are deliberately excluded. -/
def distinctPairProducts (forms : I → Fin 3 → K)
    (p : {p : I × I // p.1 ≠ p.2}) : Fin 6 → K :=
  PrymIndependent.quadraticProduct (forms p.val.1) (forms p.val.2)

omit [Fintype I] in
/-- An actual basis triple contained in the family has distinct indices. -/
theorem basis_member_indices_injective (forms : I → Fin 3 → K) (indices : Fin 3 → I)
    (hb : ∀ k, forms (indices k) = Pi.basisFun K (Fin 3) k) :
    Function.Injective indices := by
  intro j k hjk
  apply (Pi.basisFun K (Fin 3)).injective
  rw [← hb j, ← hb k, hjk]

omit [Fintype I] in
/-- A form whose coordinates are all nonzero cannot be one of the supplied
three coordinate-basis members. -/
theorem fourth_ne_basis_members (forms : I → Fin 3 → K) (indices : Fin 3 → I)
    (hb : ∀ k, forms (indices k) = Pi.basisFun K (Fin 3) k)
    (fourth : I) (hf : ∀ k, forms fourth k ≠ 0) :
    ∀ k, fourth ≠ indices k := by
  intro k he
  have hn := hf
  rw [he, hb k] at hn
  fin_cases k
  · exact hn 1 (by simp [Pi.basisFun_apply])
  · exact hn 0 (by simp [Pi.basisFun_apply])
  · exact hn 0 (by simp [Pi.basisFun_apply])

/-- The six ordered pairs used by the constructive six-product certificate. -/
def sixDistinctPairs (indices : Fin 3 → I) (fourth : I) : Fin 6 → I × I :=
  ![(indices 0, indices 1), (indices 0, indices 2), (indices 1, indices 2),
    (indices 0, fourth), (indices 1, fourth), (indices 2, fourth)]

omit [Fintype I] in
theorem sixDistinctPairs_ne (indices : Fin 3 → I) (fourth : I)
    (hi : Function.Injective indices) (hf : ∀ k, fourth ≠ indices k) :
    ∀ j, (sixDistinctPairs indices fourth j).1 ≠ (sixDistinctPairs indices fourth j).2 := by
  intro j
  fin_cases j
  · exact hi.ne (by decide : (0 : Fin 3) ≠ 1)
  · exact hi.ne (by decide : (0 : Fin 3) ≠ 2)
  · exact hi.ne (by decide : (1 : Fin 3) ≠ 2)
  · exact (hf 0).symm
  · exact (hf 1).symm
  · exact (hf 2).symm

omit [Fintype I] in
/-- A contained basis triple and one form off the three coordinate hyperplanes
give a six-product subfamily spanning every formal quadratic coefficient. -/
theorem distinctPairProducts_span_of_basis_and_fourth
    (forms : I → Fin 3 → K) (indices : Fin 3 → I)
    (hb : ∀ k, forms (indices k) = Pi.basisFun K (Fin 3) k)
    (fourth : I) (hf : ∀ k, forms fourth k ≠ 0) :
    Submodule.span K (Set.range (distinctPairProducts forms)) = ⊤ := by
  classical
  have hi := basis_member_indices_injective forms indices hb
  have hfi := fourth_ne_basis_members forms indices hb fourth hf
  have hp := sixDistinctPairs_ne indices fourth hi hfi
  have h0 : forms (indices 0) = ![1,0,0] := by
    rw [hb 0]
    ext k
    fin_cases k <;> simp [Pi.basisFun_apply]
  have h1 : forms (indices 1) = ![0,1,0] := by
    rw [hb 1]
    ext k
    fin_cases k <;> simp [Pi.basisFun_apply]
  have h2 : forms (indices 2) = ![0,0,1] := by
    rw [hb 2]
    ext k
    fin_cases k <;> simp [Pi.basisFun_apply]
  have hproducts (j : Fin 6) :
      distinctPairProducts forms ⟨sixDistinctPairs indices fourth j, hp j⟩ =
        PrymIndependent.sixProducts (forms fourth 0) (forms fourth 1) (forms fourth 2) j := by
    fin_cases j <;>
      simp [distinctPairProducts, sixDistinctPairs, PrymIndependent.sixProducts,
        PrymIndependent.quadraticProduct, h0, h1, h2]
  have hsubset :
      Set.range (PrymIndependent.sixProducts (forms fourth 0) (forms fourth 1)
        (forms fourth 2)) ⊆ Set.range (distinctPairProducts forms) := by
    rintro p ⟨j, rfl⟩
    exact ⟨⟨sixDistinctPairs indices fourth j, hp j⟩, hproducts j⟩
  apply le_antisymm le_top
  rw [← PrymIndependent.sixProducts_span (forms fourth 0) (forms fourth 1)
    (forms fourth 2) (isUnit_iff_ne_zero.mpr (hf 0))
      (isUnit_iff_ne_zero.mpr (hf 1)) (isUnit_iff_ne_zero.mpr (hf 2))]
  exact Submodule.span_mono hsubset

/-- The finite incidence criterion concludes complete distinct-pair product
coverage. All basis forms are supplied as actual members of the finite family. -/
theorem distinctPairProducts_span_of_incidence (forms : I → Fin 3 → K)
    (indices : Fin 3 → I)
    (hb : ∀ k, forms (indices k) = Pi.basisFun K (Fin 3) k)
    (q : ℕ) (hcard : 3 * q < Fintype.card I)
    (hcount : ∀ k, (coordinateZeroSet forms k).card ≤ q) :
    Submodule.span K (Set.range (distinctPairProducts forms)) = ⊤ := by
  obtain ⟨fourth, hf⟩ := exists_all_coordinates_nonzero forms q hcard hcount
  exact distinctPairProducts_span_of_basis_and_fourth forms indices hb fourth hf

/-- Coordinates of an actual finite family of linear forms in an arbitrary
supplied basis. The basis may itself be selected from that family. -/
def basisCoordinates {V : Type*} [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin 3) K V) (forms : I → V) : I → Fin 3 → K :=
  fun i k => b.repr (forms i) k

/-- Basis-free input adapter: an actual basis triple is contained in the family,
and the incidence counts are measured in its coordinates. The conclusion gives
all quadratic coefficients in that basis. Bitangents, theta characteristics,
Bézout bounds, and curve multiplication are external geometric inputs. -/
theorem basis_distinctPairProducts_span_of_incidence
    {V : Type*} [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin 3) K V) (forms : I → V) (indices : Fin 3 → I)
    (hm : ∀ k, forms (indices k) = b k)
    (q : ℕ) (hcard : 3 * q < Fintype.card I)
    (hcount : ∀ k, (coordinateZeroSet (basisCoordinates b forms) k).card ≤ q) :
    Submodule.span K (Set.range (distinctPairProducts (basisCoordinates b forms))) = ⊤ := by
  apply distinctPairProducts_span_of_incidence (basisCoordinates b forms) indices
    ?_ q hcard hcount
  intro k
  ext j
  by_cases h : k = j
  · subst j
    simp [basisCoordinates, hm, Pi.basisFun_apply]
  · simp [basisCoordinates, hm, Pi.basisFun_apply, Ne.symm h]

/-- At the equality threshold, three forms can each miss exactly one coordinate.
This is a counterexample to replacing `3*q < card` by `3*q ≤ card` in the
coordinate-incidence existence lemma, which has no contained-basis hypothesis. -/
def thresholdForms : Fin 3 → Fin 3 → ℚ := fun i k => if i = k then 0 else 1

theorem threshold_coordinateZeroSet (k : Fin 3) :
    coordinateZeroSet thresholdForms k = {k} := by
  classical
  ext i
  by_cases h : i = k <;> simp [coordinateZeroSet, thresholdForms, h]

theorem incidence_equality_counterexample :
    Fintype.card (Fin 3) = 3 * 1 ∧
      (∀ k, (coordinateZeroSet thresholdForms k).card ≤ 1) ∧
      ¬ ∃ i, ∀ k, thresholdForms i k ≠ 0 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro k
    rw [threshold_coordinateZeroSet]
    simp
  · rintro ⟨i, hi⟩
    exact hi i (by simp [thresholdForms])

end ArithCoh.Parshin.PrymM3
