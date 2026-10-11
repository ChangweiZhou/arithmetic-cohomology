import RequestProject.Parshin.PicardCompletedCharacters.Projection
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardCompletedCharacters
open MvPowerSeries PicardToricIntegration
variable {R : Type*} [CommRing R]
lemma projection_base_pow (s : R) (k : ZMod 3) (b : SeriesNode (s^3)) (m : ℕ) :
    projection s k (completedBaseMap s b * seriesU s ^ m) =
      if (m : ZMod 3) = k then completedBaseMap s b * seriesU s ^ m else 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [completedBaseMap_mk]
  change projection s k (Ideal.Quotient.mk _ (expand 3 (by decide) p) *
    (Ideal.Quotient.mk _ (X 0))^m) = _
  rw [← map_pow,← map_mul,projection_mk,mul_comm, X_pow_eq]
  rw [slice_monomial_expand]
  have hw : weight (Finsupp.single (0 : Fin 2) m) = (m : ZMod 3) := by simp [weight]
  rw [hw]
  split_ifs <;> simp only [map_zero,map_mul,← X_pow_eq,map_pow,mul_comm,seriesU]

lemma projection_residue (s : R) (k : ZMod 3) (b : SeriesNode (s^3)) (r : CubeResidue) :
    projection s k (completedBaseMap s b * seriesU s^(r 0).val * seriesV s^(r 1).val) =
      if weight (residueExponent r) = k then
        completedBaseMap s b * seriesU s^(r 0).val * seriesV s^(r 1).val else 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [completedBaseMap_mk]
  change projection s k (Ideal.Quotient.mk _ (expand 3 (by decide) p) *
    (Ideal.Quotient.mk _ (X 0))^(r 0).val * (Ideal.Quotient.mk _ (X 1))^(r 1).val) = _
  rw [← map_pow,← map_pow,← map_mul,← map_mul,projection_mk]
  have he : expand 3 (by decide) p * X 0^(r 0).val * X 1^(r 1).val =
      monomial (residueExponent r) 1 * expand 3 (by decide) p := by
    rw [PicardInvariantNormalization.residue_monomial]
    ring
  rw [he,slice_monomial_expand]
  split_ifs <;> simp only [map_zero,map_mul,PicardInvariantNormalization.residue_monomial,
    map_pow,mul_assoc,mul_comm,mul_left_comm,seriesU,seriesV]

lemma projection_twice (s : R) (i j : ZMod 3) (x : SeriesNode s) :
    projection s i (projection s j x) = if j = i then projection s j x else 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [projection_mk,projection_mk]
  have hh : slice i (slice j p) = if j = i then slice j p else 0 := by
    ext d
    rw [slice_coeff,slice_coeff]
    by_cases hi : weight d = i <;> by_cases hj : weight d = j <;>
      by_cases hji : j = i <;> simp [hi,hj,hji,slice_coeff] <;> aesop
  rw [hh]
  split_ifs <;> simp [projection_mk]

lemma projection_sum (s : R) (x : SeriesNode s) :
    ∑ k : ZMod 3, projection s k x = x := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [projection_mk,← map_sum]
  congr 1
  ext d
  rw [map_sum]
  simp only [slice_coeff]
  simpa only [eq_comm,Finset.mem_univ,ite_true] using
    Finset.sum_ite_eq' Finset.univ (weight d) (fun _ => coeff d p)
end ArithCoh.Parshin.PicardCompletedCharacters
