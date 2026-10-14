module

public import RequestProject.Archimedean.WentworthCircleAbsD

set_option autoImplicit false

/-!
# The literal reduced inverse of 2|D| on the original Haar circle

UNCOMPILED CANDIDATE. The full two-sided original Fourier transform and
maximal |D| domain are retained. Frequency zero is sent to zero, while
every other frequency is divided by 2|n|. This is the receiving multiplier
for the original two-cap relative correction (2|D|)⁻¹Q; it is not a
definition or identification of a physical zeta determinant.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle
open scoped ENNReal
attribute [-simp] coeff_eq_integral

def reducedInvWeight (n : ℤ) : ℝ := (frequency n)⁻¹

private theorem reducedInvWeight_nonneg (n : ℤ) : 0 ≤ reducedInvWeight n :=
  inv_nonneg.mpr (frequency_nonneg n)

private theorem reducedInvWeight_le_one (n : ℤ) : reducedInvWeight n ≤ 1 := by
  by_cases hn : n = 0
  · simp [reducedInvWeight, hn]
  · apply inv_le_one_of_one_le₀
    have hn' : 1 ≤ n.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
    change (1 : ℝ) ≤ (n.natAbs : ℝ)
    exact_mod_cast hn'

private theorem reducedInv_term_norm_le (f : H) (n : ℤ) :
    ‖(reducedInvWeight n : ℂ) * coeff f n‖ ≤ ‖coeff f n‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (reducedInvWeight_nonneg n)]
  exact (mul_le_mul_of_nonneg_right (reducedInvWeight_le_one n) (norm_nonneg _)).trans_eq
    (one_mul _)

private theorem reducedInv_finite_sum_le (f : H) (s : Finset ℤ) :
    ∑ n ∈ s, ‖(reducedInvWeight n : ℂ) * coeff f n‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  calc
    _ ≤ ∑ n ∈ s, ‖coeff f n‖ ^ 2 := Finset.sum_le_sum (fun n _ =>
      pow_le_pow_left₀ (norm_nonneg _) (reducedInv_term_norm_le f n) 2)
    _ ≤ ‖f‖ ^ 2 := by
      simpa only [show (2 : ENNReal).toReal = 2 by norm_num,
        Real.rpow_two, coeff, transform.norm_map] using
        lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ENNReal).toReal)
          (transform f) s

def reducedInvCoefficients (f : H) : Coeff :=
  ⟨fun n => (reducedInvWeight n : ℂ) * coeff f n, by
    apply memℓp_gen' (C := ‖f‖ ^ 2)
    intro s
    simpa only [show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_two] using
      reducedInv_finite_sum_le f s⟩

def reducedInvFunction (f : H) : H := transform.symm (reducedInvCoefficients f)

private theorem coeff_reducedInvFunction (f : H) (n : ℤ) :
    coeff (reducedInvFunction f) n = (reducedInvWeight n : ℂ) * coeff f n := by
  change transform (transform.symm (reducedInvCoefficients f)) n = _
  rw [transform.apply_symm_apply]
  rfl

private theorem reducedInvFunction_norm_le (f : H) : ‖reducedInvFunction f‖ ≤ ‖f‖ := by
  rw [reducedInvFunction, transform.symm.norm_map]
  apply lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ENNReal).toReal)
    (norm_nonneg f)
  intro s
  simpa only [show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_two] using
    reducedInv_finite_sum_le f s

def reducedInvLinear : H →ₗ[ℂ] H where
  toFun := reducedInvFunction
  map_add' f g := by
    apply coeff_ext
    intro n
    simp only [coeff_reducedInvFunction, coeff_add, mul_add]
  map_smul' c f := by
    apply coeff_ext
    intro n
    simp only [coeff_reducedInvFunction, coeff_smul, mul_left_comm,
      RingHom.id_apply]

/-- The original coefficient multiplier 1/|n|, extended by zero on the constant mode. -/
def reducedAbsDInverse : H →L[ℂ] H :=
  LinearMap.mkContinuous reducedInvLinear 1 (by
    intro f
    simpa only [one_mul] using reducedInvFunction_norm_le f)

theorem coeff_reducedAbsDInverse (f : H) (n : ℤ) :
    coeff (reducedAbsDInverse f) n = ((frequency n)⁻¹ : ℂ) * coeff f n := by
  simpa only [reducedInvWeight, Complex.ofReal_inv] using coeff_reducedInvFunction f n

theorem reducedAbsDInverse_norm_le : ‖reducedAbsDInverse‖ ≤ 1 := by
  apply reducedAbsDInverse.opNorm_le_bound (by norm_num)
  intro f
  simpa only [one_mul] using reducedInvFunction_norm_le f

private theorem reducedInv_frequency_product (f : H) (n : ℤ) :
    (frequency n : ℂ) * coeff (reducedAbsDInverse f) n =
      coeff (f - coeff f 0 • mode 0) n := by
  rw [coeff_reducedAbsDInverse]
  have hsub : coeff (f - coeff f 0 • mode 0) n =
      coeff f n - coeff f 0 * coeff (mode 0) n := by
    change transform (f - coeff f 0 • mode 0) n = _
    simp [map_sub, coeff, map_smul, lp.coeFn_sub, lp.coeFn_smul]
  rw [hsub, coeff_mode]
  by_cases hn : n = 0
  · subst n
    simp
  · have hf : (frequency n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((frequency_eq_zero n).not.mpr hn)
    simp only [Ne.symm hn, if_false, mul_zero, sub_zero, Complex.ofReal_inv]
    rw [← mul_assoc, mul_inv_cancel₀ hf, one_mul]

/-- The inverse output belongs to the actual maximal first-order domain. -/
theorem reducedAbsDInverse_mem_domain (f : H) : reducedAbsDInverse f ∈ absDDomain := by
  change Memℓp (fun n => (frequency n : ℂ) * coeff (reducedAbsDInverse f) n) 2
  simp_rw [reducedInv_frequency_product]
  exact lp.memℓp (transform (f - coeff f 0 • mode 0))

/-- The product |D||D|⁻¹ is the literal projection away from the original constant mode. -/
theorem absD_reducedAbsDInverse (f : H) :
    absD ⟨reducedAbsDInverse f, reducedAbsDInverse_mem_domain f⟩ =
      f - coeff f 0 • mode 0 := by
  apply coeff_ext
  intro n
  rw [coeff_absD]
  exact reducedInv_frequency_product f n

/-- The relative perturbation of 2|D| uses this precise factor 1/2. -/
def reducedTwoAbsDInverse : H →L[ℂ] H := (2 : ℂ)⁻¹ • reducedAbsDInverse

theorem coeff_reducedTwoAbsDInverse (f : H) (n : ℤ) :
    coeff (reducedTwoAbsDInverse f) n =
      (2 : ℂ)⁻¹ * ((frequency n)⁻¹ : ℂ) * coeff f n := by
  simp only [reducedTwoAbsDInverse, ContinuousLinearMap.smul_apply,
    coeff_smul, coeff_reducedAbsDInverse, mul_assoc]

theorem reducedTwoAbsDInverse_constant_coefficient (f : H) :
    coeff (reducedTwoAbsDInverse f) 0 = 0 := by
  simp [coeff_reducedTwoAbsDInverse]

theorem reducedTwoAbsDInverse_norm_le : ‖reducedTwoAbsDInverse‖ ≤ (1 / 2 : ℝ) := by
  rw [reducedTwoAbsDInverse, norm_smul]
  calc
    _ ≤ ‖(2 : ℂ)⁻¹‖ * 1 :=
      mul_le_mul_of_nonneg_left reducedAbsDInverse_norm_le (norm_nonneg _)
    _ = _ := by norm_num

theorem reducedTwoAbsDInverse_mem_domain (f : H) :
    reducedTwoAbsDInverse f ∈ absDDomain :=
  absDDomain.smul_mem (2 : ℂ)⁻¹ (reducedAbsDInverse_mem_domain f)

/-- On the original mean-zero boundary space, 2|D| has the constructed right inverse. -/
theorem twoAbsD_reducedTwoAbsDInverse_of_meanZero (f : H) (hf : coeff f 0 = 0) :
    (2 : ℂ) • absD ⟨reducedTwoAbsDInverse f, reducedTwoAbsDInverse_mem_domain f⟩ = f := by
  apply coeff_ext
  intro n
  rw [coeff_smul, coeff_absD, coeff_reducedTwoAbsDInverse]
  by_cases hn : n = 0
  · subst n
    simp [hf]
  · have hw : (frequency n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((frequency_eq_zero n).not.mpr hn)
    push_cast
    field_simp

/-- The exact action on both signed geometric Fourier modes, including zero. -/
theorem reducedTwoAbsDInverse_mode (m : ℤ) :
    reducedTwoAbsDInverse (mode m) =
      ((2 : ℂ)⁻¹ * (frequency m : ℂ)⁻¹) • mode m := by
  apply coeff_ext
  intro n
  rw [coeff_reducedTwoAbsDInverse, coeff_smul]
  simp only [coeff_mode]
  split_ifs with h
  · subst n
    simp
  · simp

/-- The same inverse is a left inverse on the original mean-zero maximal domain. -/
theorem reducedTwoAbsDInverse_twoAbsD_of_meanZero (f : absDDomain)
    (hf : coeff f.val 0 = 0) :
    reducedTwoAbsDInverse ((2 : ℂ) • absD f) = f.val := by
  apply coeff_ext
  intro n
  rw [coeff_reducedTwoAbsDInverse, coeff_smul, coeff_absD]
  by_cases hn : n = 0
  · subst n
    simp [hf]
  · have hw : (frequency n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((frequency_eq_zero n).not.mpr hn)
    push_cast
    field_simp

end ArithCoh.Archimedean.WentworthCircle
end
