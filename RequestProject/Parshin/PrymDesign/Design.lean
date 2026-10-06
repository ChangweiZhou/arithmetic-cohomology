module
public import RequestProject.Parshin.PrymBoundary.Census
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymDesign
open PrymPair PrymBoundary

/-- Every determinant edge has two distinct endpoints. -/
theorem support_subset (z : Label × Label) (_hz : z ∈ goodLabels) :
    pairSupport z.1 z.2 ⊆ twoLabels := by
  intro K hK
  simp only [pairSupport, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hK
  rcases hK with ⟨a, ha, c, hc, rfl⟩ | ⟨a, ha, c, hc, rfl⟩
  · have haJ := (Finset.mem_inter.mp ha).2
    have hcJ := Finset.mem_compl.mp hc
    have hac : a ≠ c := by intro he; exact hcJ (he ▸ haJ)
    simp [twoLabels, Finset.mem_powersetCard, hac]
  · have haJ := (Finset.mem_sdiff.mp ha).2
    have hac : a ≠ c := by intro he; exact haJ (he.symm ▸ hc)
    simp [twoLabels, Finset.mem_powersetCard, hac]

theorem incidence_count (K : Edge) (hK : K ∈ twoLabels) :
    (goodLabels.filter (fun z => K ∈ pairSupport z.1 z.2)).card = 140 := by
  have he : goodLabels.filter (fun z => K ∈ pairSupport z.1 z.2) =
      statusPairs K false false := by
    ext z
    simp only [statusPairs, Finset.mem_filter]
    constructor
    · rintro ⟨hz, hs⟩
      exact ⟨hz, (support_toric_criterion K hK z hz).mp hs⟩
    · rintro ⟨hz, hs⟩
      exact ⟨hz, (support_toric_criterion K hK z hz).mpr hs⟩
  rw [he, census_00 K hK]

/-- Canonically oriented edge monomials; frame signs are treated separately. -/
@[to_additive cost]
def monomial {M : Type*} [CommMonoid M] (d : Edge → M) (z : Label × Label) : M :=
  ∏ e ∈ pairSupport z.1 z.2, d e

@[to_additive total_cost]
theorem total_monomial {M : Type*} [CommMonoid M] (d : Edge → M) :
    (∏ z ∈ goodLabels, monomial d z) = ∏ e ∈ twoLabels, (d e)^140 := by
  have he (z : Label × Label) (hz : z ∈ goodLabels) :
      monomial d z = ∏ e ∈ twoLabels, if e ∈ pairSupport z.1 z.2 then d e else 1 := by
    unfold monomial
    rw [← Finset.prod_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨support_subset z hz h, h⟩, fun h => h.2⟩
  calc
    _ = ∏ z ∈ goodLabels, ∏ e ∈ twoLabels,
        if e ∈ pairSupport z.1 z.2 then d e else 1 := Finset.prod_congr rfl he
    _ = ∏ e ∈ twoLabels, ∏ z ∈ goodLabels,
        if e ∈ pairSupport z.1 z.2 then d e else 1 := Finset.prod_comm
    _ = ∏ e ∈ twoLabels, (d e)^140 := by
      apply Finset.prod_congr rfl
      intro e he
      rw [← Finset.prod_filter, Finset.prod_const, incidence_count e he]

/-- Squared branch-difference product. -/
def discriminant {M : Type*} [CommMonoid M] (d : Edge → M) : M :=
  ∏ e ∈ twoLabels, (d e)^2

theorem discriminant_norm {M : Type*} [CommMonoid M] (d : Edge → M) :
    (∏ z ∈ goodLabels, monomial d z) = (discriminant d)^70 := by
  rw [total_monomial, discriminant, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro e _
  rw [← pow_mul]

/-- Arbitrary local determinant orientations contribute only their product sign. -/
theorem signed_norm {R : Type*} [CommRing R] (d : Edge → R)
    (ε : Label × Label → R) :
    (∏ z ∈ goodLabels, ε z * monomial d z) =
      (∏ z ∈ goodLabels, ε z) * (discriminant d)^70 := by
  rw [Finset.prod_mul_distrib, discriminant_norm]

/-- The exact average, without division or any positivity assumption. -/
theorem exact_total_cost (w : Edge → ℚ) :
    (∑ z ∈ goodLabels, ∑ e ∈ pairSupport z.1 z.2, w e) =
      140 * ∑ e ∈ twoLabels, w e := by
  simpa [nsmul_eq_mul, ← Finset.mul_sum] using total_cost w

/-- A selected pair always costs at most one eighth of the discriminant order. -/
theorem exists_cheap_pair (w : Edge → ℚ) : ∃ z ∈ goodLabels,
    8 * (∑ e ∈ pairSupport z.1 z.2, w e) ≤ 2 * ∑ e ∈ twoLabels, w e := by
  have hn : goodLabels.Nonempty := Finset.card_pos.mp (by rw [good_pair_count]; norm_num)
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image goodLabels
    (fun z => ∑ e ∈ pairSupport z.1 z.2, w e) hn
  refine ⟨z, hz, ?_⟩
  have hh := Finset.sum_le_sum (fun y hy => hmin y hy)
  have hc : (∑ _y ∈ goodLabels, ∑ e ∈ pairSupport z.1 z.2, w e) =
      560 * (∑ e ∈ pairSupport z.1 z.2, w e) := by
    rw [Finset.sum_const, good_pair_count, nsmul_eq_mul]
    norm_num
  rw [hc, exact_total_cost] at hh
  linarith
end ArithCoh.Parshin.PrymDesign
