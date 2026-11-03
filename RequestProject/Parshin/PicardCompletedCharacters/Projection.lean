import RequestProject.Parshin.PicardCompletedCharacters.Slices
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardCompletedCharacters
open MvPowerSeries PicardToricIntegration
variable {R : Type*} [CommRing R]

def projection (s : R) (k : ZMod 3) : SeriesNode s →+ SeriesNode s :=
  QuotientAddGroup.lift (Ideal.span {seriesNodeEquation s}).toAddSubgroup
    ((Ideal.Quotient.mk _).toAddMonoidHom.comp (slice k)) (by
      intro p hp
      obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton'.mp hp
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change slice k (a * seriesNodeEquation s) ∈ _
      rw [mul_comm,slice_node_multiple]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
lemma projection_mk (s : R) (k : ZMod 3) (p : BivariateSeries R) :
    projection s k (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (slice k p) := rfl
lemma weight_add (d e : Fin 2 →₀ ℕ) : weight (d+e) = weight d + weight e := by
  simp [weight]
  ring
lemma weight_of_divisible (d : Fin 2 →₀ ℕ) (h : ∀ i, 3 ∣ d i) : weight d = 0 := by
  obtain ⟨a,ha⟩ := h 0
  obtain ⟨b,hb⟩ := h 1
  have h3 : (3 : ZMod 3) = 0 := by decide
  simp [weight,ha,hb,h3]

lemma slice_monomial_expand (k : ZMod 3) (e : Fin 2 →₀ ℕ) (p : BivariateSeries R) :
    slice k (monomial e 1 * expand 3 (by decide) p) =
      if weight e = k then monomial e 1 * expand 3 (by decide) p else 0 := by
  ext d
  rw [slice_coeff,coeff_monomial_mul]
  by_cases hle : e ≤ d
  · rw [if_pos hle,one_mul]
    by_cases hd : ∀ i, 3 ∣ (d-e) i
    · have hw : weight d = weight e := by
        have he : d = e + (d-e) := (add_tsub_cancel_of_le hle).symm
        rw [he,weight_add,weight_of_divisible _ hd,add_zero]
      rw [hw]
      split_ifs with hk
      · rw [coeff_monomial_mul,if_pos hle,one_mul]
      · rfl
    · obtain ⟨i,hi⟩ := not_forall.mp hd
      rw [coeff_expand_of_not_dvd 3 (by decide) p hi]
      split_ifs <;> simp only [map_zero,coeff_monomial_mul,if_pos hle,one_mul,
        coeff_expand_of_not_dvd 3 (by decide) p hi]
  · rw [if_neg hle]
    split_ifs <;> simp only [map_zero,coeff_monomial_mul,if_neg hle]

lemma projection_base (s : R) (k : ZMod 3) (b : SeriesNode (s^3)) :
    projection s k (completedBaseMap s b) = if k = 0 then completedBaseMap s b else 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [completedBaseMap_mk,projection_mk]
  have hh := slice_monomial_expand k (0 : Fin 2 →₀ ℕ) p
  simp only [monomial_zero_one,one_mul] at hh
  simp only [weight,Finsupp.zero_apply,Nat.cast_zero,sub_zero] at hh
  rw [hh]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk,Ne.symm hk]
end ArithCoh.Parshin.PicardCompletedCharacters
