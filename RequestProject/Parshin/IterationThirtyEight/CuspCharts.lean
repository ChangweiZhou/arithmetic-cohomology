import RequestProject.Parshin.IterationThirtyEight.OddUnits
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyEight
open ArithCoh.Parshin.IterationThirtySeven
variable {K : Type*} [Field K] [CharZero K]

theorem inverse_finite_value (v : AddValuation K (WithTop ℚ))
    {x : K} (hx : x≠0) {a : ℚ} (ha : v x=(a:WithTop ℚ)) :
    v x⁻¹=((-a:ℚ):WithTop ℚ) := by
  obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr (inv_ne_zero hx))
  have he := v.map_mul x x⁻¹
  rw [mul_inv_cancel₀ hx,v.map_one,ha,←hb,←WithTop.coe_add] at he
  have hab : a+b=0 := by exact_mod_cast he.symm
  have hb' : b=-a := by linarith
  rw [←hb,hb']

theorem normalized_16 (v : AddValuation K (WithTop ℚ)) (h2 : v 2=1) : v 16=4 := by
  rw [show (16:K)=2^4 by norm_num,v.map_pow,h2]
  change (4:ℕ) • ((1:ℚ):WithTop ℚ)=((4:ℚ):WithTop ℚ)
  rw [←WithTop.coe_nsmul]
  norm_num

theorem depth_four_unit_parameter (v : AddValuation K (WithTop ℚ))
    (h2 : v 2=1) {x : K} (hx : v x=4) : v (x/16)=0 := by
  have hi := inverse_finite_value v (by norm_num : (16:K)≠0)
    (show v (16:K)=((4:ℚ):WithTop ℚ) from normalized_16 v h2)
  rw [div_eq_mul_inv,v.map_mul,hx,hi]
  change ((4:ℚ):WithTop ℚ)+((-4:ℚ):WithTop ℚ)=0
  rw [←WithTop.coe_add]
  norm_num

/-- The three ordered boundary charts have a genuine unit coordinate.
This is a field-coordinate normalization, not a wild stable-model theorem. -/
theorem ordered_cusp_unit_charts (v : AddValuation K (WithTop ℚ))
    {l : K} (h2 : v 2=1) (hJ : v (legendreJ l)=0) :
    (∃ t : K, v t=0 ∧ l=16*t) ∨
    (∃ t : K, v t=0 ∧ l=1-16*t) ∨
    (∃ t : K, v t=0 ∧ l=(16*t)⁻¹) := by
  have hc := legendre_unit_avoids_cusps v hJ
  rcases dyadic_cross_ratio_rigidity v hc.1 hc.2 h2 hJ with h | h | h
  · left
    refine ⟨l/16,depth_four_unit_parameter v h2 h.1,?_⟩
    field_simp <;>ring
  · right;left
    refine ⟨(1-l)/16,depth_four_unit_parameter v h2 h.2,?_⟩
    field_simp <;>ring
  · right;right
    have hi : v l⁻¹=4 := by
      have hv := inverse_finite_value v hc.1 h.1
      simpa using hv
    refine ⟨l⁻¹/16,depth_four_unit_parameter v h2 hi,?_⟩
    rw [mul_div_cancel₀ _ (by norm_num : (16:K)≠0),inv_inv]

/-- An S3 cross-ratio representative is always at the same exact depth. -/
theorem j_preserving_depth_four_representative (v : AddValuation K (WithTop ℚ))
    {l : K} (h2 : v 2=1) (hJ : v (legendreJ l)=0) :
    ∃ u : K, (u=l ∨ u=1-l ∨ u=l⁻¹) ∧
      legendreJ u=legendreJ l ∧ v u=4 ∧ v (1-u)=0 := by
  have hc := legendre_unit_avoids_cusps v hJ
  rcases dyadic_cross_ratio_rigidity v hc.1 hc.2 h2 hJ with h | h | h
  · exact ⟨l,Or.inl rfl,rfl,h⟩
  · refine ⟨1-l,Or.inr (Or.inl rfl),legendreJ_one_sub l,h.2,?_⟩
    convert h.1 using 1 <;>congr 1 <;>ring
  · have hi : v l⁻¹=((4:ℚ):WithTop ℚ) := by
      simpa using inverse_finite_value v hc.1 h.1
    exact ⟨l⁻¹,Or.inr (Or.inr rfl),legendreJ_inv hc.1 hc.2,
      hi,(positive_cusp_values v hi (by norm_num : (0:ℚ)<4)).1⟩
theorem odd_j_ordered_unit_charts (v : AddValuation K (WithTop ℚ))
    (h2 : v 2=1) {j : ℤ} (hj : Odd j) {l : K} (he : legendreJ l=(j:K)) :
    (∃ t : K, v t=0 ∧ l=16*t) ∨
    (∃ t : K, v t=0 ∧ l=1-16*t) ∨
    (∃ t : K, v t=0 ∧ l=(16*t)⁻¹) := by
  apply ordered_cusp_unit_charts v h2
  rw [he,odd_int_value_zero v h2 hj]
end ArithCoh.Parshin.IterationThirtyEight
