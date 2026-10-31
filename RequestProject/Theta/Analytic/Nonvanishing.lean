module

public import RequestProject.Theta.Analytic.Summable
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# θ is not identically zero: the constant Fourier coefficient (milestone T1)

For every `y ∈ ℝ^ι`, `∫_{[0,1]^ι} θ(x + iy, Ω) dx = 1` (`integral_riemannTheta_cube`):
termwise, `∫_{[0,1]^ι} exp(2πi nᵀ(x+iy)) dx` vanishes unless `n = 0`, and the interchange of
`∫` and `Σ'` is justified by `integral_tsum_of_summable_integral_norm` (the term norms do
not depend on `x`). Hence `riemannTheta_ne_zero` and `riemannTheta_ne_zero_somewhere`.

The cube is `Π_i (0,1]` with the product of the restricted Lebesgue measures
(`cubeMeasure ι`).
-/

@[expose] public noncomputable section

open Complex Filter Topology Set Matrix MeasureTheory
open scoped Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι]

/-- Lebesgue measure on the unit cube `(0,1]^ι`. -/
def cubeMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => volume.restrict (Ioc (0 : ℝ) 1)

theorem isProbabilityMeasure_Ioc01 : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp⟩

theorem isProbabilityMeasure_cubeMeasure : IsProbabilityMeasure (cubeMeasure ι) := by
  haveI := isProbabilityMeasure_Ioc01
  unfold cubeMeasure
  infer_instance

/-- One-variable Fourier coefficient: `∫_0^1 exp(2πi k (t + is)) dt = [k = 0]`. -/
theorem integral_exp_int_Ioc (k : ℤ) (s : ℝ) :
    ∫ t in Ioc (0 : ℝ) 1, cexp (2 * π * I * ((k : ℂ) * ((t : ℂ) + s * I))) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · rw [← intervalIntegral.integral_of_le zero_le_one]
    have hsplit : ∀ t : ℝ, cexp (2 * π * I * ((k : ℂ) * ((t : ℂ) + s * I))) =
        cexp (2 * π * I * ((k : ℂ) * (s * I))) * cexp ((2 * π * I * k) * t) := by
      intro t
      rw [← Complex.exp_add]
      congr 1
      ring
    simp_rw [hsplit]
    have hc : (2 * π * I * k : ℂ) ≠ 0 := by
      simp [hk, Real.pi_ne_zero, I_ne_zero]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
    have h1 : cexp (2 * π * I * k * ((1 : ℝ) : ℂ)) = 1 := by
      rw [ofReal_one, mul_one, show (2 * π * I * k : ℂ) = k * (2 * π * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]
    simp

/-- Product form of a theta term on the horizontal slice `x + iy`. -/
theorem thetaTerm_real_add_I (Ω : Matrix ι ι ℂ) (y : ι → ℝ) (n : ι → ℤ) (x : ι → ℝ) :
    thetaTerm Ω (fun i => (x i : ℂ) + y i * I) n =
      cexp (π * I * ∑ i, ∑ j, (n i : ℂ) * Ω i j * n j) *
        ∏ i, cexp (2 * π * I * ((n i : ℂ) * ((x i : ℂ) + y i * I))) := by
  rw [thetaTerm, Complex.exp_add, Finset.mul_sum (s := Finset.univ) (a := 2 * π * I),
    Complex.exp_sum]

theorem norm_thetaTerm_real_add_I (Ω : Matrix ι ι ℂ) (y : ι → ℝ) (n : ι → ℤ) (x : ι → ℝ) :
    ‖thetaTerm Ω (fun i => (x i : ℂ) + y i * I) n‖ =
      ‖thetaTerm Ω (fun i => (y i : ℂ) * I) n‖ := by
  rw [norm_thetaTerm, norm_thetaTerm]
  simp

theorem continuous_thetaTerm_real_add_I (Ω : Matrix ι ι ℂ) (y : ι → ℝ) (n : ι → ℤ) :
    Continuous fun x : ι → ℝ => thetaTerm Ω (fun i => (x i : ℂ) + y i * I) n := by
  unfold thetaTerm
  fun_prop

theorem integrable_thetaTerm_cube (Ω : Matrix ι ι ℂ) (y : ι → ℝ) (n : ι → ℤ) :
    Integrable (fun x : ι → ℝ => thetaTerm Ω (fun i => (x i : ℂ) + y i * I) n)
      (cubeMeasure ι) := by
  haveI := isProbabilityMeasure_cubeMeasure (ι := ι)
  exact (integrable_const ‖thetaTerm Ω (fun i => (y i : ℂ) * I) n‖).mono'
    (continuous_thetaTerm_real_add_I Ω y n).aestronglyMeasurable
    (ae_of_all _ fun x => (norm_thetaTerm_real_add_I Ω y n x).le)

/-- Termwise Fourier coefficient: `∫_{[0,1]^ι} θ-term_n(x + iy) dx = [n = 0]`. -/
theorem integral_thetaTerm_cube (Ω : Matrix ι ι ℂ) (y : ι → ℝ) (n : ι → ℤ) :
    ∫ x, thetaTerm Ω (fun i => (x i : ℂ) + y i * I) n ∂(cubeMeasure ι) =
      if n = 0 then 1 else 0 := by
  simp_rw [thetaTerm_real_add_I]
  rw [integral_const_mul]
  have hprod := integral_fintype_prod_eq_prod
    (μ := fun _ : ι => volume.restrict (Ioc (0 : ℝ) 1))
    (fun i (t : ℝ) => cexp (2 * π * I * ((n i : ℂ) * ((t : ℂ) + y i * I))))
  simp only at hprod
  rw [cubeMeasure, hprod]
  simp_rw [integral_exp_int_Ioc]
  by_cases hn : n = 0
  · subst hn
    simp
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hn (funext h)
    rw [if_neg hn, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

/-- **Constant Fourier coefficient of θ**: `∫_{[0,1]^ι} θ(x + iy, Ω) dx = 1`. -/
theorem integral_riemannTheta_cube {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    (y : ι → ℝ) :
    ∫ x, riemannTheta Ω (fun i => (x i : ℂ) + y i * I) ∂(cubeMeasure ι) = 1 := by
  haveI := isProbabilityMeasure_cubeMeasure (ι := ι)
  have hsum : Summable fun n : ι → ℤ =>
      ∫ x, ‖thetaTerm Ω (fun i => (x i : ℂ) + y i * I) n‖ ∂(cubeMeasure ι) := by
    simp_rw [norm_thetaTerm_real_add_I]
    simpa using summable_norm_thetaTerm hΩ (fun i => (y i : ℂ) * I)
  unfold riemannTheta
  rw [← integral_tsum_of_summable_integral_norm (integrable_thetaTerm_cube Ω y) hsum]
  simp_rw [integral_thetaTerm_cube]
  exact tsum_ite_eq 0 1

/-- **Non-vanishing**: θ(·, Ω) is not the zero function. -/
theorem riemannTheta_ne_zero {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef) :
    riemannTheta Ω ≠ 0 := by
  intro h
  have := integral_riemannTheta_cube hΩ 0
  simp [h] at this

/-- **Non-vanishing**: θ(z, Ω) ≠ 0 for some z. -/
theorem riemannTheta_ne_zero_somewhere {Ω : Matrix ι ι ℂ}
    (hΩ : (Ω.map Complex.im).PosDef) : ∃ z, riemannTheta Ω z ≠ 0 := by
  by_contra h
  push_neg at h
  exact riemannTheta_ne_zero hΩ (funext h)

end ArithCoh.Theta
