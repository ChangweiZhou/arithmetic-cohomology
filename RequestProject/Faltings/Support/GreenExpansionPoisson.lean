module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Poisson summation for the two-sided exponential (row E07 support)

For `β : ℝ`, `c > 0`, the function `φ(u) = e^{2πiβu - 2πc|u|}` has Fourier transform
`𝓕φ(ξ) = c / (π (c² + (β - ξ)²))`. Poisson summation then gives, for `0 ≤ t < 1`,

`Σ_n e^{2πint} / ((n - β)² + c²) = (π/c) (e^{Pt}/(1 - e^P) + e^{Qt} e^{-Q}/(1 - e^{-Q}))`,

with `P = 2πiβ - 2πc`, `Q = 2πiβ + 2πc` (`faltingsGreen_hasSum_poisson_row`).
-/

@[expose] public noncomputable section

open Complex Filter Topology MeasureTheory Asymptotics
open scoped Real FourierTransform

namespace ArithCoh.Faltings.Support

/-- The two-sided exponential `φ(u) = e^{2πiβu - 2πc|u|}`. -/
def faltingsGreenTwoSidedExp (β c : ℝ) (u : ℝ) : ℂ :=
  cexp (2 * π * I * β * u - ((2 * π * c * |u| : ℝ) : ℂ))

theorem faltingsGreenTwoSidedExp_continuous (β c : ℝ) :
    Continuous (faltingsGreenTwoSidedExp β c) := by
  unfold faltingsGreenTwoSidedExp; fun_prop

theorem faltingsGreenTwoSidedExp_norm (β c u : ℝ) :
    ‖faltingsGreenTwoSidedExp β c u‖ = Real.exp (-(2 * π * c * |u|)) := by
  unfold faltingsGreenTwoSidedExp
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.sub_re, Complex.mul_re]

theorem faltingsGreenTwoSidedExp_of_nonneg (β c : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    faltingsGreenTwoSidedExp β c u = cexp ((2 * π * I * β - 2 * π * c) * u) := by
  unfold faltingsGreenTwoSidedExp
  rw [abs_of_nonneg hu]; congr 1; push_cast; ring

theorem faltingsGreenTwoSidedExp_of_nonpos (β c : ℝ) {u : ℝ} (hu : u ≤ 0) :
    faltingsGreenTwoSidedExp β c u = cexp ((2 * π * I * β + 2 * π * c) * u) := by
  unfold faltingsGreenTwoSidedExp
  rw [abs_of_nonpos hu]; congr 1; push_cast; ring

/-- The Fourier transform of the two-sided exponential. -/
theorem faltingsGreenTwoSidedExp_fourier (β : ℝ) {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    𝓕 (faltingsGreenTwoSidedExp β c) ξ = (c / (π * (c ^ 2 + (β - ξ) ^ 2)) : ℝ) := by
  rw [Real.fourier_real_eq]
  set P : ℂ := 2 * π * I * (β - ξ) - 2 * π * c with hP
  set Q : ℂ := 2 * π * I * (β - ξ) + 2 * π * c with hQ
  have hPre : P.re < 0 := by
    simp [hP, Complex.sub_re, Complex.mul_re]; positivity
  have hQre : 0 < Q.re := by
    simp [hQ, Complex.add_re, Complex.mul_re]; positivity
  have hint : ∀ u : ℝ, Real.fourierChar (-(u * ξ)) • faltingsGreenTwoSidedExp β c u =
      cexp (2 * π * I * β * u - ((2 * π * c * |u| : ℝ) : ℂ) - 2 * π * I * ξ * u) := by
    intro u
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, faltingsGreenTwoSidedExp,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hint]
  have hR : ∀ u ∈ Set.Ioi (0 : ℝ),
      cexp (2 * π * I * β * u - ((2 * π * c * |u| : ℝ) : ℂ) - 2 * π * I * ξ * u) =
        cexp (P * u) := by
    intro u hu
    rw [abs_of_pos (Set.mem_Ioi.1 hu)]; congr 1; rw [hP]; push_cast; ring
  have hL : ∀ u ∈ Set.Iic (0 : ℝ),
      cexp (2 * π * I * β * u - ((2 * π * c * |u| : ℝ) : ℂ) - 2 * π * I * ξ * u) =
        cexp (Q * u) := by
    intro u hu
    rw [abs_of_nonpos (Set.mem_Iic.1 hu)]; congr 1; rw [hQ]; push_cast; ring
  have hiR : IntegrableOn (fun u : ℝ =>
      cexp (2 * π * I * β * u - ((2 * π * c * |u| : ℝ) : ℂ) - 2 * π * I * ξ * u))
      (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hPre 0).congr_fun (fun u hu => (hR u hu).symm)
      measurableSet_Ioi
  have hiL : IntegrableOn (fun u : ℝ =>
      cexp (2 * π * I * β * u - ((2 * π * c * |u| : ℝ) : ℂ) - 2 * π * I * ξ * u))
      (Set.Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hQre 0).congr_fun (fun u hu => (hL u hu).symm)
      measurableSet_Iic
  rw [← intervalIntegral.integral_Iic_add_Ioi hiL hiR, setIntegral_congr_fun measurableSet_Ioi hR,
    setIntegral_congr_fun measurableSet_Iic hL, integral_exp_mul_complex_Ioi hPre,
    integral_exp_mul_complex_Iic hQre]
  have hP0 : P ≠ 0 := fun h => by rw [h] at hPre; simp at hPre
  have hQ0 : Q ≠ 0 := fun h => by rw [h] at hQre; simp at hQre
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hPQ : P * Q = -(4 * π ^ 2 * ((c ^ 2 + (β - ξ) ^ 2 : ℝ) : ℂ)) := by
    rw [hP, hQ]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hpos : (0 : ℝ) < c ^ 2 + (β - ξ) ^ 2 := by positivity
  rw [div_add_div _ _ hQ0 hP0, div_eq_iff (mul_ne_zero hQ0 hP0)]
  rw [mul_comm Q P, hPQ, hP, hQ]
  have hpos' : ((c ^ 2 + (β - ξ) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast at hpos' ⊢
  field_simp
  ring

theorem faltingsGreen_rpow_neg_two {u : ℝ} (_hu : u ≠ 0) : |u| ^ (-2 : ℝ) = 1 / u ^ 2 := by
  rw [Real.rpow_neg (abs_nonneg u), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    sq_abs, one_div]

theorem faltingsGreenTwoSidedExp_isBigO (β : ℝ) {c : ℝ} (hc : 0 < c) :
    faltingsGreenTwoSidedExp β c =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  refine IsBigO.of_bound (1 / (2 * π ^ 2 * c ^ 2)) ?_
  filter_upwards [(isCompact_singleton : IsCompact ({0} : Set ℝ)).compl_mem_cocompact] with u hu
  have hu0 : u ≠ 0 := hu
  rw [faltingsGreenTwoSidedExp_norm, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _),
    faltingsGreen_rpow_neg_two hu0]
  set y := 2 * π * c * |u| with hy
  have hy0 : 0 < y := by have := abs_pos.2 hu0; positivity
  have hq := Real.quadratic_le_exp_of_nonneg hy0.le
  have hexp : Real.exp (-y) = 1 / Real.exp y := by rw [Real.exp_neg, one_div]
  rw [hexp, div_le_iff₀ (Real.exp_pos _)]
  have hu2 : 0 < u ^ 2 := by positivity
  have hyy : y ^ 2 = 4 * π ^ 2 * c ^ 2 * u ^ 2 := by rw [hy, mul_pow, sq_abs]; ring
  have hk : 0 < 2 * π ^ 2 * c ^ 2 := by positivity
  rw [div_mul_div_comm, one_mul, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
  nlinarith

theorem faltingsGreenTwoSidedExp_fourier_isBigO (β : ℝ) {c : ℝ} (hc : 0 < c) :
    𝓕 (faltingsGreenTwoSidedExp β c) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  refine IsBigO.of_bound ((c ^ 2 + β ^ 2) / (π * c)) ?_
  filter_upwards [(isCompact_singleton : IsCompact ({0} : Set ℝ)).compl_mem_cocompact] with ξ hξ
  have hξ0 : ξ ≠ 0 := hξ
  rw [faltingsGreenTwoSidedExp_fourier β hc, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _), faltingsGreen_rpow_neg_two hξ0]
  have hd : 0 < c ^ 2 + (β - ξ) ^ 2 := by positivity
  have hξ2 : 0 < ξ ^ 2 := by positivity
  rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : c ^ 2 * ξ ^ 2 ≤ (c ^ 2 + (β - ξ) ^ 2) * (c ^ 2 + β ^ 2) := by
    nlinarith [sq_nonneg (c ^ 2 - (ξ - β) * β)]
  have := Real.pi_pos
  nlinarith [mul_le_mul_of_nonneg_left key (le_of_lt (mul_pos this hc))]

/-- The periodization of `φ` in closed form, for `0 ≤ t < 1`. -/
theorem faltingsGreenTwoSidedExp_hasSum_periodize (β : ℝ) {c : ℝ} (hc : 0 < c) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun j : ℤ => faltingsGreenTwoSidedExp β c (t + j))
      (cexp ((2 * π * I * β - 2 * π * c) * t) / (1 - cexp (2 * π * I * β - 2 * π * c)) +
        cexp ((2 * π * I * β + 2 * π * c) * t) * cexp (-(2 * π * I * β + 2 * π * c)) /
          (1 - cexp (-(2 * π * I * β + 2 * π * c)))) := by
  set P : ℂ := 2 * π * I * β - 2 * π * c with hP
  set Q : ℂ := 2 * π * I * β + 2 * π * c with hQ
  have hnP : ‖cexp P‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simp [hP, Complex.sub_re, Complex.mul_re]; positivity
  have hnQ : ‖cexp (-Q)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simp [hQ, Complex.add_re, Complex.mul_re]; positivity
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert (hasSum_geometric_of_norm_lt_one hnP).mul_left (cexp (P * t)) using 1
    · funext n
      rw [faltingsGreenTwoSidedExp_of_nonneg β c (by positivity), ← Complex.exp_nat_mul,
        ← Complex.exp_add]
      congr 1; push_cast; ring
  · convert (hasSum_geometric_of_norm_lt_one hnQ).mul_left (cexp (Q * t) * cexp (-Q)) using 1
    · funext n
      rw [faltingsGreenTwoSidedExp_of_nonpos β c (by push_cast; linarith),
        ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring

/-- **The Poisson row**: for `c > 0` and `0 ≤ t < 1`,
`Σ_n e^{2πint} / ((n - β)² + c²) = (π/c)(e^{Pt}/(1 - e^P) + e^{Qt} e^{-Q}/(1 - e^{-Q}))`. -/
theorem faltingsGreen_hasSum_poisson_row (β : ℝ) {c : ℝ} (hc : 0 < c) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun n : ℤ => cexp (2 * π * I * n * t) / (((n - β) ^ 2 + c ^ 2 : ℝ) : ℂ))
      ((π / c : ℝ) * (cexp ((2 * π * I * β - 2 * π * c) * t) /
          (1 - cexp (2 * π * I * β - 2 * π * c)) +
        cexp ((2 * π * I * β + 2 * π * c) * t) * cexp (-(2 * π * I * β + 2 * π * c)) /
          (1 - cexp (-(2 * π * I * β + 2 * π * c))))) := by
  have hFs : Summable fun n : ℤ => 𝓕 (faltingsGreenTwoSidedExp β c) n :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((faltingsGreenTwoSidedExp_fourier_isBigO β hc).comp_tendsto Int.tendsto_coe_cofinite)
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (faltingsGreenTwoSidedExp_continuous β c) one_lt_two
    (faltingsGreenTwoSidedExp_isBigO β hc) hFs t
  rw [(faltingsGreenTwoSidedExp_hasSum_periodize β hc ht0 ht1).tsum_eq] at hpois
  have hS : Summable fun n : ℤ => 𝓕 (faltingsGreenTwoSidedExp β c) n *
      fourier n (t : UnitAddCircle) := by
    refine Summable.of_norm ((hFs.norm).congr fun n => ?_)
    rw [norm_mul, fourier_coe_apply]
    rw [show 2 * (π : ℂ) * I * n * t / ((1 : ℝ) : ℂ) = ((2 * π * n * t : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hpt : ∀ n : ℤ, cexp (2 * π * I * n * t) / (((n - β) ^ 2 + c ^ 2 : ℝ) : ℂ) =
      (π / c : ℝ) * (𝓕 (faltingsGreenTwoSidedExp β c) n * fourier n (t : UnitAddCircle)) := by
    intro n
    rw [faltingsGreenTwoSidedExp_fourier β hc, fourier_coe_apply]
    have hd : (0 : ℝ) < (n - β) ^ 2 + c ^ 2 := by positivity
    have hd' : ((((n : ℝ) - β) ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hd2 : (((c ^ 2 + (β - n) ^ 2 : ℝ)) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < c ^ 2 + (β - n) ^ 2).ne'
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hsq : ((((n : ℝ) - β) ^ 2 + c ^ 2 : ℝ) : ℂ) = ((c ^ 2 + (β - n) ^ 2 : ℝ) : ℂ) := by
      congr 1; ring
    rw [hsq]
    push_cast at hd2 ⊢
    field_simp
  simp_rw [hpt]
  rw [hpois]
  exact hS.hasSum.mul_left _

end ArithCoh.Faltings.Support
