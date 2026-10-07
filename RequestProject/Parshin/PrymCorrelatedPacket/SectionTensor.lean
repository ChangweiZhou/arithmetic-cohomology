import RequestProject.Parshin.PrymAdelicPacket.FractionalPacket

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField

namespace ArithCoh.Parshin.MetrizedFractionalLine

/-!
Section compatibility for the actual tensor operations on metrized
fractional ideals. Archimedean formulas follow from the absolute-value
logarithm rules. Finite section formulas are derived using the proved
number-field product-formula section identity and tensor degrees.
The sections are elements of the common number field, rather than
independently chosen local frames.
-/

variable {K : Type*} [Field K] [NumberField K]

theorem infiniteSectionLogNorm_tensor (L M : MetrizedFractionalLine K)
    {c d : K} (hc : c ≠ 0) (hd : d ≠ 0) :
    (L.tensor M).infiniteSectionLogNorm (c*d) =
      L.infiniteSectionLogNorm c + M.infiniteSectionLogNorm d := by
  unfold infiniteSectionLogNorm tensor
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_mul, Real.log_mul ((map_ne_zero w).mpr hc) ((map_ne_zero w).mpr hd)]
  ring

theorem finiteSectionDegree_tensor (L M : MetrizedFractionalLine K)
    {c d : K} (hc : c ≠ 0) (hd : d ≠ 0) :
    (L.tensor M).finiteSectionDegree (c*d) =
      L.finiteSectionDegree c + M.finiteSectionDegree d := by
  have hT := (L.tensor M).degree_eq_section (mul_ne_zero hc hd)
  rw [tensor_degree, infiniteSectionLogNorm_tensor L M hc hd] at hT
  have hL := L.degree_eq_section hc
  have hM := M.degree_eq_section hd
  linear_combination hL + hM - hT

/-- The log-inverse identity is valid even at zero; only finite section
formulas below require the section to be nonzero. -/
theorem infiniteSectionLogNorm_dual (L : MetrizedFractionalLine K) (c : K) :
    L.dual.infiniteSectionLogNorm c⁻¹ = -L.infiniteSectionLogNorm c := by
  unfold infiniteSectionLogNorm dual
  simp_rw [map_inv₀, Real.log_inv]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem finiteSectionDegree_dual (L : MetrizedFractionalLine K)
    {c : K} (hc : c ≠ 0) :
    L.dual.finiteSectionDegree c⁻¹ = -L.finiteSectionDegree c := by
  have hD := L.dual.degree_eq_section (inv_ne_zero hc)
  rw [dual_degree, infiniteSectionLogNorm_dual] at hD
  have hL := L.degree_eq_section hc
  linear_combination -hD - hL

theorem infiniteSectionLogNorm_tensorPower (L : MetrizedFractionalLine K)
    {c : K} (hc : c ≠ 0) (n : ℕ) :
    (L.tensorPower n).infiniteSectionLogNorm (c^n) =
      (n : ℝ) * L.infiniteSectionLogNorm c := by
  induction n with
  | zero => simp [tensorPower, MetrizedFractionalLine.unit, infiniteSectionLogNorm]
  | succ n ih =>
    rw [tensorPower, pow_succ,
      infiniteSectionLogNorm_tensor (L.tensorPower n) L (pow_ne_zero n hc) hc, ih]
    push_cast
    ring

theorem finiteSectionDegree_tensorPower (L : MetrizedFractionalLine K)
    {c : K} (hc : c ≠ 0) (n : ℕ) :
    (L.tensorPower n).finiteSectionDegree (c^n) =
      (n : ℝ) * L.finiteSectionDegree c := by
  have hP := (L.tensorPower n).degree_eq_section (pow_ne_zero n hc)
  rw [tensorPower_degree, infiniteSectionLogNorm_tensorPower L hc n] at hP
  have hL := L.degree_eq_section hc
  linear_combination (n : ℝ) * hL - hP

theorem infiniteSectionLogNorm_finiteTensor {I : Type*} [Fintype I]
    (L : I → MetrizedFractionalLine K) (c : I → K) (hc : ∀ i, c i ≠ 0) :
    (finiteTensor L).infiniteSectionLogNorm (∏ i, c i) =
      ∑ i, (L i).infiniteSectionLogNorm (c i) := by
  have hlogs : ∀ w : InfinitePlace K,
      Real.log (w (∏ i, c i)) = ∑ i, Real.log (w (c i)) := by
    intro w
    rw [map_prod, Real.log_prod (fun i _ => (map_ne_zero w).mpr (hc i))]
  unfold infiniteSectionLogNorm finiteTensor
  simp_rw [hlogs, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem finiteSectionDegree_finiteTensor {I : Type*} [Fintype I]
    (L : I → MetrizedFractionalLine K) (c : I → K) (hc : ∀ i, c i ≠ 0) :
    (finiteTensor L).finiteSectionDegree (∏ i, c i) =
      ∑ i, (L i).finiteSectionDegree (c i) := by
  have hprod : (∏ i, c i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)
  have hP := (finiteTensor L).degree_eq_section hprod
  rw [finiteTensor_degree, infiniteSectionLogNorm_finiteTensor L c hc] at hP
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => (L i).degree_eq_section (hc i))
  simp only [Finset.sum_sub_distrib] at hs
  linear_combination hs - hP

end ArithCoh.Parshin.MetrizedFractionalLine
