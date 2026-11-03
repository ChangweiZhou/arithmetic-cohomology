module
public import RequestProject.Parshin.YuanDGHThickness.CubicUnits
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.YuanDGHThickness
open Polynomial

noncomputable def cubicPolynomial (n : ℤ) : ℤ[X] :=
  X^3-C n*X^2+C (n-1)*X+1

theorem cubicPolynomial_monic (n : ℤ) : (cubicPolynomial n).Monic := by
  apply monic_of_degree_le 3
  · unfold cubicPolynomial
    compute_degree; norm_num
  · simp [cubicPolynomial, coeff_one]
    rw [← C_eq_intCast]
    simp only [coeff_C, show (2:ℕ) ≠ 0 by decide, ite_false]

theorem cubicPolynomial_aeval {A : Type*} [CommRing A] [Algebra ℤ A]
    (n : ℤ) (t : A) : aeval t (cubicPolynomial n) = cubic (n:A) t := by
  simp [cubicPolynomial, cubic]

theorem root_is_algebraic_integer {A : Type*} [CommRing A] [Algebra ℤ A]
    (n : ℤ) (t : A) (hf : cubic (n:A) t = 0) : IsIntegral ℤ t := by
  refine ⟨cubicPolynomial n, cubicPolynomial_monic n, ?_⟩
  change aeval t (cubicPolynomial n) = 0
  rwa [cubicPolynomial_aeval]

theorem quotient_values_integral {F : Type*} [Field F] [Algebra ℤ F]
    (n : ℤ) (t : F) (hf : cubic (n:F) t = 0) :
    IsIntegral ℤ (J t) ∧ IsIntegral ℤ (Jstar t) := by
  have ht := root_is_algebraic_integer n t hf
  have hz (k : ℤ) : IsIntegral ℤ (k:F) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := F) (x := k))
  have hu : IsIntegral ℤ (rootInverse (n:F) t) := by
    unfold rootInverse
    simpa using ((ht.pow 2).neg.add ((hz n).mul ht)).sub ((hz n).sub (hz 1))
  have hv : IsIntegral ℤ (complementInverse (n:F) t) := by
    unfold complementInverse
    simpa using ((((hz 1).sub ht).pow 2).add
      (((hz n).sub (hz 3)).mul ((hz 1).sub ht))).add ((hz 2).sub (hz n))
  rw [(quotient_polynomial_forms (n:F) t hf).1, (quotient_polynomial_forms (n:F) t hf).2]
  constructor
  · simpa using (((hz 64).mul (((hz 1).add ((hz 3).mul ht)).pow 3)).mul hu).mul (hv.pow 2)
  · simpa using (((hz 64).mul (((hz 4).sub ((hz 3).mul ht)).pow 3)).mul hv).mul (hu.pow 2)

theorem no_integer_root (n t : ℤ) (hn : 4 ≤ n) : cubic n t ≠ 0 := by
  intro hf
  have ht := (cubic_roots_are_units n t hf).1
  rcases Int.isUnit_iff.mp ht with h | h
  · subst t
    norm_num [cubic] at hf
  · subst t
    have he : cubic n (-1) = 1-2*n := by unfold cubic; ring
    rw [he] at hf
    omega

theorem no_rational_root (n : ℤ) (hn : 4 ≤ n) (t : ℚ) : cubic (n:ℚ) t ≠ 0 := by
  intro hf
  have he : aeval t (cubicPolynomial n) = 0 := by rwa [cubicPolynomial_aeval]
  obtain ⟨k, hk, _⟩ := exists_integer_of_is_root_of_monic (cubicPolynomial_monic n) he
  have hf' : cubic (n:ℚ) (k:ℚ) = 0 := by simpa [hk] using hf
  have hki : cubic n k = 0 := by
    unfold cubic at hf' ⊢
    exact_mod_cast hf'
  exact no_integer_root n k hn hki

theorem cubic_irreducible_over_rat (n : ℤ) (hn : 4 ≤ n) :
    Irreducible ((cubicPolynomial n).map (Int.castRingHom ℚ)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have hc : (cubicPolynomial n).coeff 3 = 1 := by
      simp [cubicPolynomial, coeff_one]
      rw [← C_eq_intCast]
      simp only [coeff_C, show (2:ℕ) ≠ 0 by decide, ite_false]
    have hupper : (cubicPolynomial n).natDegree ≤ 3 := by
      unfold cubicPolynomial
      compute_degree
    have hd : (cubicPolynomial n).natDegree = 3 :=
      natDegree_eq_of_le_of_coeff_ne_zero hupper (by rw [hc]; exact one_ne_zero)
    rw [natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℚ)), hd]
    decide
  · intro t ht
    apply no_rational_root n hn t
    simpa [Polynomial.IsRoot, cubicPolynomial, cubic] using ht

/-- The stress test uses genuine integer parameters. Both integral quotient values
escape every size bound at the same real embedding. The number-field Weil-height
average remains a separate input, not a substituted real size function. -/
theorem integral_simultaneous_unbounded (B : ℝ) :
    ∃ (n : ℕ) (r : ℝ), 14 ≤ n ∧ cubic (n:ℝ) r = 0 ∧
      IsIntegral ℤ (J r) ∧ IsIntegral ℤ (Jstar r) ∧ B < |J r| ∧ B < |Jstar r| := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 14 (B+3))
  have hn14 : (14:ℝ) ≤ n := le_trans (le_max_left _ _) hn.le
  have hB : B+3 ≤ (n:ℝ) := le_trans (le_max_right _ _) hn.le
  obtain ⟨r, hr, hu, hf⟩ := exists_near_one_root (n:ℝ) (by linarith)
  have hi := quotient_values_integral (n:ℤ) r (by simpa using hf)
  have hJ := J_lower_bound (n:ℝ) r (by linarith) hr hu
  have hS := Jstar_lower_bound (n:ℝ) r hn14 hr hu
  exact ⟨n, r, by exact_mod_cast hn14, hf, hi.1, hi.2,
    by nlinarith [sq_nonneg ((n:ℝ)-3)], by linarith⟩

theorem integral_simultaneous_log_unbounded (B : ℝ) :
    ∃ (n : ℕ) (r : ℝ), 14 ≤ n ∧ cubic (n:ℝ) r = 0 ∧
      IsIntegral ℤ (J r) ∧ IsIntegral ℤ (Jstar r) ∧
      B < Real.log |J r|/3 ∧ B < Real.log |Jstar r|/3 := by
  obtain ⟨n, r, hn, hf, hi, hs, hj, hk⟩ :=
    integral_simultaneous_unbounded (Real.exp (3*B))
  have hp := Real.exp_pos (3*B)
  have hlogJ := (Real.lt_log_iff_exp_lt (lt_trans hp hj)).mpr hj
  have hlogS := (Real.lt_log_iff_exp_lt (lt_trans hp hk)).mpr hk
  exact ⟨n, r, hn, hf, hi, hs, by linarith, by linarith⟩

/-- Even choosing the cheaper of the two archimedean contributions cannot give
a uniform bound on this integral algebraic parameter domain. -/
theorem no_uniform_integral_switch_log_bound :
    ¬ ∃ B : ℝ, ∀ (n : ℕ) (r : ℝ), 14 ≤ n → cubic (n:ℝ) r = 0 →
      IsIntegral ℤ (J r) → IsIntegral ℤ (Jstar r) →
      min (Real.log |J r|/3) (Real.log |Jstar r|/3) ≤ B := by
  rintro ⟨B, hb⟩
  obtain ⟨n, r, hn, hf, hi, hs, hj, hk⟩ := integral_simultaneous_log_unbounded B
  exact (not_le_of_gt (lt_min hj hk)) (hb n r hn hf hi hs)

/-- One cubic embedding contributes a third of the log-size to the normalized
height. The actual height comparison is supplied explicitly. -/
theorem cubic_embedding_height_bounds (n r hJ hS : ℝ) (hn : 14 ≤ n)
    (hr : 1 < r) (hu : r < 1+2/(n-2))
    (hheightJ : Real.log |J r|/3 ≤ hJ)
    (hheightS : Real.log |Jstar r|/3 ≤ hS) :
    Real.log (512*(n-2)^2)/3 ≤ hJ ∧ Real.log (n-2)/3 ≤ hS := by
  have hd : 0 < n-2 := by linarith
  have hj := Real.log_le_log (by positivity : 0 < 512*(n-2)^2)
    (J_lower_bound n r (by linarith) hr hu)
  have hs := Real.log_le_log hd (Jstar_lower_bound n r hn hr hu)
  constructor <;> linarith

end ArithCoh.Parshin.YuanDGHThickness
