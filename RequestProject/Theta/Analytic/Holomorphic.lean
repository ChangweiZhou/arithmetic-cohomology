module

public import RequestProject.Theta.Analytic.Summable
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Holomorphy of the Riemann theta function in `z` (milestone T1)

`riemannTheta_differentiable : Differentiable ℂ (riemannTheta Ω)` on `ι → ℂ`, from
`hasFDerivAt_tsum_of_isPreconnected` on unit balls, with the derivative majorant of
`exists_summable_bound`. Mathlib has no Hartogs theorem, so we state complex
(Fréchet) differentiability, not analyticity.
-/

@[expose] public noncomputable section

open Complex Filter Topology Set Matrix
open scoped Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι]

/-- The derivative of `z ↦ Σ nᵢ zᵢ`, i.e. the linear form `v ↦ Σ nᵢ vᵢ`. -/
def intForm (n : ι → ℤ) : (ι → ℂ) →L[ℂ] ℂ := ∑ i, (n i : ℂ) • ContinuousLinearMap.proj i

/-- The Fréchet derivative of the theta term in `z`. -/
def thetaTermFDeriv (Ω : Matrix ι ι ℂ) (z : ι → ℂ) (n : ι → ℤ) : (ι → ℂ) →L[ℂ] ℂ :=
  thetaTerm Ω z n • ((2 * π * I) • intForm n)

theorem hasFDerivAt_thetaTerm (Ω : Matrix ι ι ℂ) (z : ι → ℂ) (n : ι → ℤ) :
    HasFDerivAt (fun w => thetaTerm Ω w n) (thetaTermFDeriv Ω z n) z := by
  have h1 : HasFDerivAt (fun w : ι → ℂ => ∑ i, (n i : ℂ) * w i) (intForm n) z := by
    unfold intForm
    apply HasFDerivAt.fun_sum
    intro i _
    exact (hasFDerivAt_apply i z).const_mul _
  have h2 := ((h1.const_mul (2 * π * I)).const_add
    (π * I * ∑ i, ∑ j, (n i : ℂ) * Ω i j * n j)).cexp
  exact h2

theorem norm_intForm_le (n : ι → ℤ) : ‖intForm n‖ ≤ ∑ i, |((n i : ℤ) : ℝ)| := by
  unfold intForm
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  have hp : ‖(ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa using norm_le_pi_norm v i
  have : ‖((n i : ℤ) : ℂ)‖ = |((n i : ℤ) : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [this]
  calc |((n i : ℤ) : ℝ)| * ‖(ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)‖
      ≤ |((n i : ℤ) : ℝ)| * 1 := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ = _ := mul_one _

theorem norm_thetaTermFDeriv_le (Ω : Matrix ι ι ℂ) (z : ι → ℂ) (n : ι → ℤ) :
    ‖thetaTermFDeriv Ω z n‖ ≤
      Real.exp (2 * π * ∑ i, |((n i : ℤ) : ℝ)|) * ‖thetaTerm Ω z n‖ := by
  unfold thetaTermFDeriv
  rw [norm_smul, norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [Real.pi_pos.le]
  rw [h2π]
  calc 2 * π * ‖intForm n‖ ≤ 2 * π * ∑ i, |((n i : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_left (norm_intForm_le n) (by positivity)
    _ ≤ 2 * π * ∑ i, |((n i : ℤ) : ℝ)| + 1 := le_add_of_nonneg_right zero_le_one
    _ ≤ _ := Real.add_one_le_exp _

/-- θ has the termwise Fréchet derivative at every point. -/
theorem hasFDerivAt_riemannTheta {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    (x : ι → ℂ) :
    HasFDerivAt (riemannTheta Ω) (∑' n, thetaTermFDeriv Ω x n) x := by
  obtain ⟨u, hu, hb⟩ := exists_summable_bound hΩ (‖x‖ + 1) (2 * π)
  have hball : ∀ y ∈ Metric.ball x 1, ‖y‖ ≤ ‖x‖ + 1 := fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have := norm_le_norm_add_norm_sub' y x
    linarith
  have := hasFDerivAt_tsum_of_isPreconnected (f := fun n w => thetaTerm Ω w n)
    (f' := fun n w => thetaTermFDeriv Ω w n) hu Metric.isOpen_ball
    (convex_ball x 1).isPreconnected
    (fun n w _ => hasFDerivAt_thetaTerm Ω w n)
    (fun n w hw => (norm_thetaTermFDeriv_le Ω w n).trans (hb w (hball w hw) n))
    (Metric.mem_ball_self one_pos) (summable_thetaTerm hΩ x) (Metric.mem_ball_self one_pos)
  exact this

/-- **Holomorphy**: θ(·, Ω) is complex differentiable on all of `ℂ^ι`. -/
theorem riemannTheta_differentiable {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef) :
    Differentiable ℂ (riemannTheta Ω) :=
  fun x => (hasFDerivAt_riemannTheta hΩ x).differentiableAt

theorem riemannTheta_continuous {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef) :
    Continuous (riemannTheta Ω) :=
  (riemannTheta_differentiable hΩ).continuous

/-- Holomorphy along every complex line (one-variable form). -/
theorem riemannTheta_differentiable_line {Ω : Matrix ι ι ℂ}
    (hΩ : (Ω.map Complex.im).PosDef) (z v : ι → ℂ) :
    Differentiable ℂ fun t : ℂ => riemannTheta Ω (z + t • v) :=
  (riemannTheta_differentiable hΩ).comp ((differentiable_const z).add
    (differentiable_id.smul_const v))

end ArithCoh.Theta
