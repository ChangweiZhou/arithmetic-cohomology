module

public import RequestProject.Theta.Analytic.Nonvanishing
public import RequestProject.Theta.Analytic.Holomorphic

/-!
# Parseval for θ on horizontal tori (roadmap row D02, auxiliary)

* `fourierChar k x = exp(2πi k·x)`, orthogonality `integral_fourierChar` on `(0,1]^ι` (from T1's
  `integral_thetaTerm_cube`);
* `thetaTerm_realVec_add`: `θ-term_n(x + w) = θ-term_n(w) · e_n(x)`;
* `integral_norm_sq_riemannTheta_cube`: for `Im Ω > 0` and any `w`,
  `∫_{(0,1]^ι} |θ(x + w, Ω)|² dx = Σ_n |θ-term_n(w)|²`.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set
open scoped Real ComplexConjugate

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι]

/-- The character `x ↦ exp(2πi k·x)` of `ℝ^ι / ℤ^ι`. -/
def fourierChar (k : ι → ℤ) (x : ι → ℝ) : ℂ := cexp (2 * π * I * ∑ i, (k i : ℂ) * (x i : ℂ))

theorem integral_fourierChar (k : ι → ℤ) :
    ∫ x, fourierChar k x ∂(cubeMeasure ι) = if k = 0 then 1 else 0 := by
  rw [← integral_thetaTerm_cube (0 : Matrix ι ι ℂ) 0 k]
  congr 1
  funext x
  simp [thetaTerm, fourierChar]

theorem norm_fourierChar (k : ι → ℤ) (x : ι → ℝ) : ‖fourierChar k x‖ = 1 := by
  rw [fourierChar, Complex.norm_exp]
  simp [Complex.mul_re, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_sum]

theorem fourierChar_mul (a b : ι → ℤ) (x : ι → ℝ) :
    fourierChar a x * fourierChar b x = fourierChar (a + b) x := by
  rw [fourierChar, fourierChar, fourierChar, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem conj_fourierChar (k : ι → ℤ) (x : ι → ℝ) : conj (fourierChar k x) = fourierChar (-k) x := by
  rw [fourierChar, fourierChar, ← Complex.exp_conj]
  congr 1
  simp [map_sum, Complex.conj_ofReal, Finset.mul_sum, map_ofNat]

theorem continuous_fourierChar (k : ι → ℤ) : Continuous (fourierChar k) := by
  unfold fourierChar
  fun_prop

/-- An integer vector as a complex vector. -/
theorem thetaTerm_realVec_add (Ω : Matrix ι ι ℂ) (w : ι → ℂ) (n : ι → ℤ) (x : ι → ℝ) :
    thetaTerm Ω (realVec x + w) n = thetaTerm Ω w n * fourierChar n x := by
  rw [thetaTerm, thetaTerm, fourierChar, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, realVec, mul_add, Finset.sum_add_distrib]
  ring

variable {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]

/-- Termwise integration of an absolutely convergent Fourier series against a bounded
continuous function. -/
theorem integral_tsum_fourier_mul (c : (ι → ℤ) → ℂ) (hc : Summable fun n => ‖c n‖)
    {g : (ι → ℝ) → ℂ} (hg : Continuous g) {C : ℝ} (hgC : ∀ x, ‖g x‖ ≤ C) :
    ∫ x, (∑' n, c n * fourierChar n x) * g x ∂μ =
      ∑' n, c n * ∫ x, fourierChar n x * g x ∂μ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hgC 0)
  have hF : ∀ n, Integrable (fun x => c n * fourierChar n x * g x) μ := fun n =>
    (integrable_const (‖c n‖ * C)).mono'
      ((continuous_const.mul (continuous_fourierChar n)).mul hg).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [norm_mul, norm_mul, norm_fourierChar, mul_one]
        exact mul_le_mul_of_nonneg_left (hgC x) (norm_nonneg _))
  have hle : ∀ n, ∫ x, ‖c n * fourierChar n x * g x‖ ∂μ ≤ ‖c n‖ * C := fun n => by
    have : ∫ x, ‖c n * fourierChar n x * g x‖ ∂μ ≤ ∫ _x, ‖c n‖ * C ∂μ :=
      integral_mono (hF n).norm (integrable_const _) fun x => by
        simp only [norm_mul, norm_fourierChar, mul_one]
        exact mul_le_mul_of_nonneg_left (hgC x) (norm_nonneg _)
    simpa using this
  have hsum : Summable fun n => ∫ x, ‖c n * fourierChar n x * g x‖ ∂μ :=
    (hc.mul_right C).of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) hle
  have h1 := integral_tsum_of_summable_integral_norm hF hsum
  simp_rw [← integral_const_mul, ← mul_assoc]
  rw [h1]
  congr 1
  funext x
  rw [tsum_mul_right]

variable {Ω : Matrix ι ι ℂ}

theorem riemannTheta_realVec_add (Ω : Matrix ι ι ℂ) (w : ι → ℂ) (x : ι → ℝ) :
    riemannTheta Ω (realVec x + w) = ∑' n, thetaTerm Ω w n * fourierChar n x := by
  simp only [riemannTheta, thetaTerm_realVec_add]

theorem norm_riemannTheta_realVec_add_le (hΩ : (Ω.map Complex.im).PosDef) (w : ι → ℂ)
    (x : ι → ℝ) : ‖riemannTheta Ω (realVec x + w)‖ ≤ ∑' n, ‖thetaTerm Ω w n‖ := by
  rw [riemannTheta_realVec_add]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · simpa [norm_mul, norm_fourierChar] using summable_norm_thetaTerm hΩ w
  · simp [norm_mul, norm_fourierChar]

theorem continuous_riemannTheta_realVec_add (hΩ : (Ω.map Complex.im).PosDef) (w : ι → ℂ) :
    Continuous fun x : ι → ℝ => riemannTheta Ω (realVec x + w) :=
  (riemannTheta_continuous hΩ).comp ((continuous_pi fun i =>
    Complex.continuous_ofReal.comp (continuous_apply i)).add continuous_const)

/-- **Parseval** on a horizontal torus, as a complex identity. -/
theorem integral_mul_conj_riemannTheta (hΩ : (Ω.map Complex.im).PosDef) (w : ι → ℂ) :
    ∫ x, riemannTheta Ω (realVec x + w) * conj (riemannTheta Ω (realVec x + w))
      ∂(cubeMeasure ι) = ∑' n, thetaTerm Ω w n * conj (thetaTerm Ω w n) := by
  haveI := isProbabilityMeasure_cubeMeasure (ι := ι)
  set a := thetaTerm Ω w
  have ha : Summable fun n => ‖a n‖ := summable_norm_thetaTerm hΩ w
  set B := ∑' n, ‖a n‖
  have hθc : Continuous fun x : ι → ℝ => conj (riemannTheta Ω (realVec x + w)) :=
    Complex.continuous_conj.comp (continuous_riemannTheta_realVec_add hΩ w)
  have hθb : ∀ x, ‖conj (riemannTheta Ω (realVec x + w))‖ ≤ B := fun x => by
    rw [Complex.norm_conj]; exact norm_riemannTheta_realVec_add_le hΩ w x
  simp_rw [riemannTheta_realVec_add Ω w]
  rw [integral_tsum_fourier_mul a ha (g := fun x => conj (∑' n, a n * fourierChar n x))
    (by simpa [riemannTheta_realVec_add] using hθc)
    (fun x => by simpa [riemannTheta_realVec_add] using hθb x)]
  congr 1
  funext n
  congr 1
  -- `∫ e_n · conj θ = conj (a n)`
  have hconj : ∀ x, conj (∑' m, a m * fourierChar m x) =
      ∑' k, conj (a (-k)) * fourierChar k x := fun x => by
    rw [Complex.conj_tsum]
    simp_rw [map_mul, conj_fourierChar]
    have := (Equiv.neg (ι → ℤ)).tsum_eq (fun k => conj (a (-k)) * fourierChar k x)
    simp only [Equiv.neg_apply, neg_neg] at this
    exact this
  simp_rw [hconj]
  have hc' : Summable fun k => ‖conj (a (-k))‖ := by
    simpa using (Equiv.neg (ι → ℤ)).summable_iff.2 ha
  simp_rw [mul_comm (fourierChar n _)]
  rw [integral_tsum_fourier_mul (fun k => conj (a (-k))) hc' (continuous_fourierChar n)
    (C := 1) (fun x => (norm_fourierChar n x).le)]
  simp_rw [fourierChar_mul, integral_fourierChar]
  rw [tsum_eq_single (-n) fun k hk => by
    rw [if_neg (fun h => hk (eq_neg_of_add_eq_zero_left h)), mul_zero]]
  simp

/-- **Parseval** on a horizontal torus:
`∫_{(0,1]^ι} |θ(x + w, Ω)|² dx = Σ_n |θ-term_n(w)|²`. -/
theorem integral_norm_sq_riemannTheta_cube (hΩ : (Ω.map Complex.im).PosDef) (w : ι → ℂ) :
    ∫ x, ‖riemannTheta Ω (realVec x + w)‖ ^ 2 ∂(cubeMeasure ι) =
      ∑' n, ‖thetaTerm Ω w n‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← integral_complex_ofReal, Complex.ofReal_tsum]
  simp_rw [h]
  exact integral_mul_conj_riemannTheta hΩ w

end ArithCoh.Theta
