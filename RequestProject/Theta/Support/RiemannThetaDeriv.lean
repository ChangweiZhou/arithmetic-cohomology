module

public import RequestProject.Theta.Support.RiemannLogDeriv
public import RequestProject.Archimedean.ChartWirtinger

/-!
# Riemann's theorem, layer R2 (regularity): directional derivatives of `θ` are holomorphic

Plan step R2 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`). Mathlib has no several-variable
"holomorphic ⇒ analytic", so the smoothness of `z ↦ ∂_u θ(L(z) − e)` (needed for the Stokes step R5
applied to the corrected log-derivative) is obtained from weighted theta series:

* `thetaW Ω c z = Σ_n c(n) e(πi nᵀΩn + 2πi nᵀz)` for weights of exponential growth;
* **`hasFDerivAt_thetaW`**, `differentiable_thetaW`;
* **`fderiv_riemannTheta_apply`**: `Dθ(z)u = thetaW Ω (n ↦ 2πi ⟨n, u⟩) z`;
* **`differentiable_fderiv_riemannTheta_apply`**: `z ↦ Dθ(z)u` is holomorphic on `ℂ^κ`.

And the `∂̄` of the real-analytic correction (step R2, `localDbar_thetaImCorr`):

* `hasFDerivAt_ofReal_im`, `localDbar_ofReal_im`: `∂̄ Im F = (i/2) conj F'` for holomorphic `F`;
* **`localDbar_thetaImCorr`**: `∂̄_z ⟨Y⁻¹ Im(L(z) − e), u⟩ = (i/2) Σ_{k,l} (Y⁻¹)_{kl} conj(L'_l(z)) u_k`.
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter
open scoped Topology Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Archimedean (localDbar dbarCoefficient_apply)

variable {κ : Type*} [Fintype κ]

/-- A weighted theta series `Σ_n c(n) thetaTerm(z, n)`. -/
def thetaW (Ω : Matrix κ κ ℂ) (c : (κ → ℤ) → ℂ) (z : κ → ℂ) : ℂ :=
  ∑' n, c n * thetaTerm Ω z n

/-- Weights of at most exponential growth. -/
def ExpBounded (c : (κ → ℤ) → ℂ) : Prop :=
  ∃ B C : ℝ, ∀ n, ‖c n‖ ≤ C * Real.exp (B * ∑ i, |((n i : ℤ) : ℝ)|)

theorem ExpBounded.exists_nonneg {c : (κ → ℤ) → ℂ} (hc : ExpBounded c) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ n, ‖c n‖ ≤ C * Real.exp (B * ∑ i, |((n i : ℤ) : ℝ)|) := by
  obtain ⟨B, C, h⟩ := hc
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (h 0)
    simpa using this
  refine ⟨|B|, C, abs_nonneg _, hC, fun n => (h n).trans ?_⟩
  have hS : 0 ≤ ∑ i, |((n i : ℤ) : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (le_abs_self B) hS)) hC

/-- **Weighted theta series are holomorphic**, with the termwise derivative. -/
theorem hasFDerivAt_thetaW {Ω : Matrix κ κ ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    {c : (κ → ℤ) → ℂ} (hc : ExpBounded c) (x : κ → ℂ) :
    HasFDerivAt (thetaW Ω c) (∑' n, c n • thetaTermFDeriv Ω x n) x := by
  obtain ⟨B, C, hB, hC, hcb⟩ := hc.exists_nonneg
  obtain ⟨u, hu, hb⟩ := exists_summable_bound hΩ (‖x‖ + 1) (B + 2 * π)
  have hball : ∀ y ∈ Metric.ball x 1, ‖y‖ ≤ ‖x‖ + 1 := fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have := norm_le_norm_add_norm_sub' y x
    linarith
  have hS : ∀ n : κ → ℤ, 0 ≤ ∑ i, |((n i : ℤ) : ℝ)| := fun n =>
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have key : ∀ n y, ‖y‖ ≤ ‖x‖ + 1 →
      C * (Real.exp (B * ∑ i, |((n i : ℤ) : ℝ)|) *
        (Real.exp (2 * π * ∑ i, |((n i : ℤ) : ℝ)|) * ‖thetaTerm Ω y n‖)) ≤ C * u n := by
    intro n y hy
    refine mul_le_mul_of_nonneg_left ?_ hC
    calc _ = Real.exp ((B + 2 * π) * ∑ i, |((n i : ℤ) : ℝ)|) * ‖thetaTerm Ω y n‖ := by
          rw [add_mul, Real.exp_add]; ring
      _ ≤ u n := hb y hy n
  have := hasFDerivAt_tsum_of_isPreconnected (f := fun n w => c n * thetaTerm Ω w n)
    (f' := fun n w => c n • thetaTermFDeriv Ω w n) (hu.mul_left C) Metric.isOpen_ball
    (convex_ball x 1).isPreconnected
    (fun n w _ => (hasFDerivAt_thetaTerm Ω w n).const_mul (c n))
    (fun n w hw => by
      rw [norm_smul]
      calc ‖c n‖ * ‖thetaTermFDeriv Ω w n‖
          ≤ (C * Real.exp (B * ∑ i, |((n i : ℤ) : ℝ)|)) *
              (Real.exp (2 * π * ∑ i, |((n i : ℤ) : ℝ)|) * ‖thetaTerm Ω w n‖) :=
            mul_le_mul (hcb n) (norm_thetaTermFDeriv_le Ω w n) (norm_nonneg _) (by positivity)
        _ = C * (Real.exp (B * ∑ i, |((n i : ℤ) : ℝ)|) *
              (Real.exp (2 * π * ∑ i, |((n i : ℤ) : ℝ)|) * ‖thetaTerm Ω w n‖)) := by ring
        _ ≤ C * u n := key n w (hball w hw))
    (Metric.mem_ball_self one_pos)
    (by
      refine Summable.of_norm_bounded (hu.mul_left C) fun n => ?_
      rw [norm_mul]
      calc ‖c n‖ * ‖thetaTerm Ω x n‖
          ≤ (C * Real.exp (B * ∑ i, |((n i : ℤ) : ℝ)|)) *
              (Real.exp (2 * π * ∑ i, |((n i : ℤ) : ℝ)|) * ‖thetaTerm Ω x n‖) := by
            refine mul_le_mul (hcb n) ?_ (norm_nonneg _) (by positivity)
            exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
        _ = C * (Real.exp (B * ∑ i, |((n i : ℤ) : ℝ)|) *
              (Real.exp (2 * π * ∑ i, |((n i : ℤ) : ℝ)|) * ‖thetaTerm Ω x n‖)) := by ring
        _ ≤ C * u n := key n x (by linarith [norm_nonneg x]))
    (Metric.mem_ball_self one_pos)
  exact this

theorem differentiable_thetaW {Ω : Matrix κ κ ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    {c : (κ → ℤ) → ℂ} (hc : ExpBounded c) : Differentiable ℂ (thetaW Ω c) :=
  fun x => (hasFDerivAt_thetaW hΩ hc x).differentiableAt

theorem thetaTermFDeriv_apply (Ω : Matrix κ κ ℂ) (z : κ → ℂ) (n : κ → ℤ) (u : κ → ℂ) :
    thetaTermFDeriv Ω z n u = (2 * π * I * thetaPair (intVec n) u) * thetaTerm Ω z n := by
  have hp : intForm n u = thetaPair (intVec n) u := by
    simp [thetaPair, intForm, intVec]
  simp only [thetaTermFDeriv, ContinuousLinearMap.smul_apply, smul_eq_mul, hp]
  ring

/-- **The directional derivative of `θ` is a weighted theta series.** -/
theorem fderiv_riemannTheta_apply {Ω : Matrix κ κ ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    (x u : κ → ℂ) :
    fderiv ℂ (riemannTheta Ω) x u = thetaW Ω (fun n => 2 * π * I * thetaPair (intVec n) u) x := by
  rw [(hasFDerivAt_riemannTheta hΩ x).fderiv]
  obtain ⟨b, hb, hbb⟩ := exists_summable_bound hΩ ‖x‖ (2 * π)
  have hsum : Summable fun n => thetaTermFDeriv Ω x n :=
    Summable.of_norm_bounded hb fun n => (norm_thetaTermFDeriv_le Ω x n).trans (hbb x le_rfl n)
  have := (ContinuousLinearMap.apply ℂ ℂ u).map_tsum hsum
  simp only [ContinuousLinearMap.apply_apply] at this
  rw [this]
  simp only [thetaTermFDeriv_apply, thetaW]

theorem expBounded_pair (u : κ → ℂ) :
    ExpBounded (fun n : κ → ℤ => 2 * π * I * thetaPair (intVec n) u) := by
  refine ⟨1, 2 * π * ‖u‖, fun n => ?_⟩
  have h1 : ‖thetaPair (intVec n) u‖ ≤ ‖u‖ * ∑ i, |((n i : ℤ) : ℝ)| := by
    unfold thetaPair intVec
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, mul_comm]
    have : ‖((n i : ℤ) : ℂ)‖ = |((n i : ℤ) : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [this]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm u i) (abs_nonneg _)
  have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [Real.pi_pos.le]
  rw [norm_mul, h2π, one_mul]
  calc 2 * π * ‖thetaPair (intVec n) u‖ ≤ 2 * π * (‖u‖ * ∑ i, |((n i : ℤ) : ℝ)|) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 2 * π * (‖u‖ * Real.exp (∑ i, |((n i : ℤ) : ℝ)|)) := by
        gcongr
        linarith [Real.add_one_le_exp (∑ i, |((n i : ℤ) : ℝ)|)]
    _ = _ := by ring

/-- **`z ↦ Dθ(z)u` is holomorphic.** -/
theorem differentiable_fderiv_riemannTheta_apply {Ω : Matrix κ κ ℂ}
    (hΩ : (Ω.map Complex.im).PosDef) (u : κ → ℂ) :
    Differentiable ℂ fun x => fderiv ℂ (riemannTheta Ω) x u := by
  have : (fun x => fderiv ℂ (riemannTheta Ω) x u) =
      thetaW Ω (fun n => 2 * π * I * thetaPair (intVec n) u) :=
    funext fun x => fderiv_riemannTheta_apply hΩ x u
  rw [this]
  exact differentiable_thetaW hΩ (expBounded_pair u)

/-! ### `∂̄` of the real-analytic correction -/

theorem hasFDerivAt_ofReal_im {F : ℂ → ℂ} {a z : ℂ} (h : HasDerivAt F a z) :
    HasFDerivAt (fun w => ((F w).im : ℂ))
      (ofRealCLM.comp (imCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ)))
      z :=
  (ofRealCLM.hasFDerivAt.comp z (imCLM.hasFDerivAt.comp z
    (h.hasFDerivAt.restrictScalars ℝ)))

/-- `∂̄ Im F = (i/2) conj F'` for holomorphic `F`. -/
theorem localDbar_ofReal_im {F : ℂ → ℂ} {a z : ℂ} (h : HasDerivAt F a z) :
    localDbar (fun w => ((F w).im : ℂ)) z = I / 2 * (starRingEnd ℂ) a := by
  rw [ArithCoh.Archimedean.localDbar, (hasFDerivAt_ofReal_im h).fderiv, dbarCoefficient_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, imCLM_apply, ofRealCLM_apply]
  apply Complex.ext <;> simp

/-- **`∂̄` of the correction**: for holomorphic `L` with `L′(z) = ω`,
`∂̄_z ⟨Y⁻¹ Im(L(z) − e), u⟩ = (i/2) Σ_{k,l} (Y⁻¹)_{kl} conj(ω_l) u_k`. -/
theorem localDbar_thetaImCorr [DecidableEq κ] (Ω : Matrix κ κ ℂ) {L : ℂ → κ → ℂ}
    {ω : κ → ℂ} {z : ℂ} (hL : HasDerivAt L ω z) (e u : κ → ℂ) :
    localDbar (fun w => thetaImCorr Ω (L w - e) u) z =
      I / 2 * ∑ k, ∑ l, (((imMat Ω)⁻¹ k l : ℝ) : ℂ) * (starRingEnd ℂ) (ω l) * u k := by
  have hcomp : ∀ l, HasDerivAt (fun w => L w l - e l) (ω l) z := fun l =>
    (hasDerivAt_pi.1 hL l).sub_const (e l)
  have hfun : (fun w => thetaImCorr Ω (L w - e) u) =
      fun w => ∑ k, ∑ l, ((((imMat Ω)⁻¹ k l : ℝ) : ℂ) * u k) * (((L w l - e l).im : ℝ) : ℂ) := by
    funext w
    simp only [thetaImCorr, mulVec, dotProduct, imVec, Pi.sub_apply, ofReal_sum, ofReal_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hD : ∀ k l, HasFDerivAt
      (fun w => ((((imMat Ω)⁻¹ k l : ℝ) : ℂ) * u k) * (((L w l - e l).im : ℝ) : ℂ))
      (((((imMat Ω)⁻¹ k l : ℝ) : ℂ) * u k) • (ofRealCLM.comp (imCLM.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (ω l)).restrictScalars ℝ)))) z :=
    fun k l => (hasFDerivAt_ofReal_im (hcomp l)).const_mul _
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => hD k l
  rw [hfun, ArithCoh.Archimedean.localDbar, hsum.fderiv, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul]
  have := localDbar_ofReal_im (hcomp l)
  rw [ArithCoh.Archimedean.localDbar, (hasFDerivAt_ofReal_im (hcomp l)).fderiv] at this
  rw [this]
  ring

end ArithCoh.Theta
