module
public import RequestProject.Parshin.PrymDesign.Enumeration
public import RequestProject.Parshin.PrymPair.Results
public import RequestProject.Parshin.PrymBoundary.Length
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymDesign
open PrymPair PrymBoundary IsDiscreteValuationRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem valuation_product {ι : Type*} (s : Finset ι) (f : ι → R) :
    addVal R (∏ i ∈ s, f i) = ∑ i ∈ s, addVal R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [addVal_one]
  | @insert i s hi ih => simp [hi, addVal_mul, ih]

/-- Actual raw determinant orders are sums of the seven unordered edge orders. -/
theorem pair_determinant_valuation (a : Fin 8 → R) (z : Label × Label)
    (hz : z ∈ goodLabels) :
    addVal R ((branchMatrix (a ∘ frames z)).det) =
      ∑ e ∈ pairSupport z.1 z.2, addVal R (edgeDifference a e) := by
  rw [frame_determinant,frames_support z hz,addVal_mul,
    addVal_eq_zero_iff.mpr (frameSign_isUnit (frames z)),zero_add,valuation_product]

/-- The full maximal-minor ideal can only improve the bound supplied by
whole-pair minors. Matrix realization is the standard local-frame input. -/
theorem fitting_bound (a : Fin 8 → R) (M : Matrix (Fin 6) (Fin 189) R)
    (l : Label × Label → (Fin 8 ≃ Fin 8))
    (s : Label × Label → (Fin 6 → Fin 189))
    (hs : ∀ z ∈ goodLabels, rawSupport (l z)=pairSupport z.1 z.2)
    (hm : ∀ z ∈ goodLabels, M.submatrix id (s z)=branchMatrix (a ∘ l z)) :
    8 * addVal R (Submodule.IsPrincipal.generator (packetMinorIdeal M)) ≤
      addVal R (discriminant (edgeDifference a)) := by
  let g := Submodule.IsPrincipal.generator (packetMinorIdeal M)
  have hle (z : Label × Label) (hz : z ∈ goodLabels) :
      addVal R g ≤ addVal R ((branchMatrix (a ∘ l z)).det) := by
    apply addVal_le_iff_dvd.mpr
    apply (Submodule.IsPrincipal.mem_iff_generator_dvd (packetMinorIdeal M)).mp
    rw [← hm z hz]
    exact Ideal.subset_span (Set.mem_range.mpr ⟨s z, rfl⟩)
  have hh := Finset.sum_le_sum hle
  have hv : (∑ z ∈ goodLabels, addVal R ((branchMatrix (a ∘ l z)).det)) =
      70 * addVal R (discriminant (edgeDifference a)) := by
    rw [← valuation_product, determinant_norm a l hs, addVal_mul]
    have hu : IsUnit (∏ z ∈ goodLabels, frameSign (R := R) (l z)) :=
      IsUnit.prod_iff.mpr (fun z _ => frameSign_isUnit (l z))
    rw [addVal_eq_zero_iff.mpr hu, zero_add, addVal_pow, nsmul_eq_mul]
    norm_cast
  rw [Finset.sum_const, good_pair_count, nsmul_eq_mul, hv] at hh
  change (560 : ℕ∞) * addVal R g ≤ 70 * addVal R (discriminant (edgeDifference a)) at hh
  have he : (560 : ℕ∞) * addVal R g = 70 * (8 * addVal R g) := by
    rw [← mul_assoc]; norm_num
  rw [he] at hh
  exact (ENat.mul_le_mul_left_iff (by norm_num : (70 : ℕ∞) ≠ 0)
    (by simp : (70 : ℕ∞) ≠ ⊤)).mp hh

/-- The ideal order is an actual quotient length when its generator is nonzero. -/
theorem fitting_length_bound (a : Fin 8 → R) (M : Matrix (Fin 6) (Fin 189) R)
    (l : Label × Label → (Fin 8 ≃ Fin 8))
    (s : Label × Label → (Fin 6 → Fin 189))
    (hs : ∀ z ∈ goodLabels, rawSupport (l z)=pairSupport z.1 z.2)
    (hm : ∀ z ∈ goodLabels, M.submatrix id (s z)=branchMatrix (a ∘ l z))
    (hd : discriminant (edgeDifference a) ≠ 0) :
    8 * Module.length R (R ⧸ packetMinorIdeal M) ≤
      addVal R (discriminant (edgeDifference a)) := by
  have hb := fitting_bound a M l s hs hm
  let g := Submodule.IsPrincipal.generator (packetMinorIdeal M)
  have hg : g ≠ 0 := by
    intro he
    change 8 * addVal R g ≤ _ at hb
    rw [he, addVal_zero] at hb
    have ht : addVal R (discriminant (edgeDifference a)) = ⊤ := by simpa using hb
    exact hd (addVal_eq_top_iff.mp ht)
  rw [← Ideal.span_singleton_generator (packetMinorIdeal M), quotient_length g hg]
  exact hb
/-- Main raw-frame packet inequality. No rank, determinant or valuation
bound is assumed; only the selected local coefficient matrices are supplied. -/
theorem raw_packet_bound (a : Fin 8 → R) (M : Matrix (Fin 6) (Fin 189) R)
    (s : Label × Label → (Fin 6 → Fin 189))
    (hm : ∀ z ∈ goodLabels, M.submatrix id (s z)=branchMatrix (a ∘ frames z)) :
    8 * addVal R (Submodule.IsPrincipal.generator (packetMinorIdeal M)) ≤
      addVal R (discriminant (edgeDifference a)) :=
  fitting_bound a M frames s frames_support hm
end ArithCoh.Parshin.PrymDesign
