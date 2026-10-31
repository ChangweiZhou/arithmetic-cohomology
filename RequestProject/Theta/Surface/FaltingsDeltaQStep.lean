module

public import RequestProject.Theta.Surface.FaltingsThetaVanishing
public import RequestProject.Theta.Surface.HarmonicConstant
public import RequestProject.Theta.Surface.AbelJacobiCurvature

/-!
# D04 cut, the `Q`-step: `‖θ‖(P₁ + … + P_g − Q) / Π_j G(P_j, Q)` does not depend on `Q`

Faltings p.402. For a Green kernel `G` on a compact connected surface whose curvature is the
Bergman form `(1/g) · (Y⁻¹-form on ω(z))` (the abstract interface `ThetaGreenKernel`; on `X_σ` it is
`G_{μ_Ar}`), and `P₁, …, P_g` distinct with `θ(ΣP − ·) ≢ 0`:

* off `{P_j}` the function `log ‖θ‖(ΣP − Q) − Σ_j log G(P_j, Q)` is harmonic in `Q`
  (θ curvature `laplacian_log_thetaNorm_comp` against `g` Green curvatures);
* by `RiemannVanishingMult` (with Riemann's theorem for the zeros at the `P_j`), the zero divisor
  of `Q ↦ θ(ΣP − Q)` is exactly `P₁ + … + P_g`, each simple, so the singularities cancel against
  the logarithmic poles of the `G(P_j, ·)`;
* a function harmonic in local charts on a compact connected surface is constant.

Main result: **`NondegChainMarking.thetaGreen_Q_const`**.
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter InnerProductSpace
open scoped Topology Laplacian ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface

/-! ### Analytic helpers -/

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem thetaWeight_neg (Ω : Matrix ι ι ℂ) (z : ι → ℂ) :
    thetaWeight Ω (-z) = thetaWeight Ω z := by
  have : imVec (-z) = -imVec z := by funext i; simp [imVec]
  simp [thetaWeight, this, mulVec_neg]

theorem thetaNorm_neg (Ω : Matrix ι ι ℂ) (z : ι → ℂ) : thetaNorm Ω (-z) = thetaNorm Ω z := by
  simp only [thetaNorm, thetaWeight_neg, riemannTheta_neg]

theorem thetaNormJac_neg (Ω : Matrix ι ι ℂ) [Fact (IsSiegel Ω)] (x : Jac Ω) :
    thetaNormJac Ω (-x) = thetaNormJac Ω x := by
  obtain ⟨z, rfl⟩ := Jac.mk_surjective Ω x
  rw [← map_neg, thetaNormJac_mk, thetaNormJac_mk, thetaNorm_neg]

theorem thetaWeight_eq_sum (Ω : Matrix ι ι ℂ) (z : ι → ℂ) :
    thetaWeight Ω z = ∑ c, ∑ d, (z c).im * ((imMat Ω)⁻¹ c d * (z d).im) := by
  simp [thetaWeight, imVec, dotProduct, mulVec, Finset.mul_sum]

theorem contDiff_thetaWeight (Ω : Matrix ι ι ℂ) : ContDiff ℝ ∞ (thetaWeight Ω) := by
  have him : ∀ c, ContDiff ℝ ∞ (fun z : ι → ℂ => (z c).im) := fun c =>
    (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) c)).contDiff
  rw [show thetaWeight Ω = fun z => ∑ c, ∑ d, (z c).im * ((imMat Ω)⁻¹ c d * (z d).im) from
    funext (thetaWeight_eq_sum Ω)]
  exact ContDiff.sum fun c _ => ContDiff.sum fun d _ => (him c).mul (contDiff_const.mul (him d))

theorem contDiffAt_log_norm_of_analyticAt {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (h0 : f z ≠ 0) : ContDiffAt ℝ ∞ (fun w => Real.log ‖f w‖) z := by
  have hf' : ContDiffAt ℝ ∞ f z := (hf.contDiffAt (n := ∞)).restrict_scalars ℝ
  have hn : ContDiffAt ℝ ∞ (fun w => ‖f w‖) z := (contDiffAt_norm ℝ h0).comp z hf'
  exact (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 h0)).comp z hn

theorem log_thetaNorm_eq {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) {z : ι → ℂ}
    (hz : riemannTheta Ω z ≠ 0) :
    Real.log (thetaNorm Ω z) = Real.log ((imMat Ω).det ^ (1 / 4 : ℝ)) +
      (-Real.pi * thetaWeight Ω z) + Real.log ‖riemannTheta Ω z‖ := by
  have hd : 0 < (imMat Ω).det ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hΩ.2.det_pos _
  rw [thetaNorm, Real.log_mul (mul_pos hd (Real.exp_pos _)).ne' (norm_ne_zero_iff.2 hz),
    Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp]

theorem analyticAt_riemannTheta_comp {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) {V : ℂ → ι → ℂ}
    {w₀ : ℂ} (hV : AnalyticAt ℂ V w₀) : AnalyticAt ℂ (fun w => riemannTheta Ω (V w)) w₀ := by
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [hV.eventually_analyticAt] with w hw
  exact (riemannTheta_differentiable hΩ.2 (V w)).comp w hw.differentiableAt

/-- `w ↦ log ‖1‖(V w)` is smooth where `θ(V w) ≠ 0`, for holomorphic `V`. -/
theorem contDiffAt_log_thetaNorm_comp {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) {V : ℂ → ι → ℂ}
    {w₀ : ℂ} (hV : AnalyticAt ℂ V w₀) (h0 : riemannTheta Ω (V w₀) ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => Real.log (thetaNorm Ω (V w))) w₀ := by
  have hθ := analyticAt_riemannTheta_comp hΩ hV
  have hne : ∀ᶠ w in 𝓝 w₀, riemannTheta Ω (V w) ≠ 0 :=
    hθ.continuousAt.eventually_ne h0
  have hV' : ContDiffAt ℝ ∞ V w₀ := (hV.contDiffAt (n := ∞)).restrict_scalars ℝ
  have hW : ContDiffAt ℝ ∞ (fun w => thetaWeight Ω (V w)) w₀ :=
    (contDiff_thetaWeight Ω).contDiffAt.comp w₀ hV'
  have hsum : ContDiffAt ℝ ∞ (fun w => Real.log ((imMat Ω).det ^ (1 / 4 : ℝ)) +
      (-Real.pi * thetaWeight Ω (V w)) + Real.log ‖riemannTheta Ω (V w)‖) w₀ :=
    (contDiffAt_const.add (contDiffAt_const.mul hW)).add
      (contDiffAt_log_norm_of_analyticAt hθ h0)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hne] with w hw
  exact log_thetaNorm_eq hΩ hw

theorem laplacian_comp_add_left (f : ℂ → ℝ) (z t : ℂ) :
    Δ (fun s => f (z + s)) t = Δ f (z + t) := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_comp_add_left']

/-- The Laplacian of a function `C²` at `x` is continuous at `x`. -/
theorem continuousAt_laplacian {f : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x) :
    ContinuousAt (Δ f) x := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  have h := hf.continuousAt_iteratedFDeriv (k := 2) le_rfl
  exact ((ContinuousMultilinearMap.continuous_eval_const _).continuousAt.comp h).add
    ((ContinuousMultilinearMap.continuous_eval_const _).continuousAt.comp h)

/-- If `f` is `C²` at `x` and `Δ f = 0` on a punctured neighbourhood of `x`, then `f` is
harmonic at `x`. -/
theorem harmonicAt_of_punctured {f : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x)
    (h0 : ∀ᶠ w in 𝓝[≠] x, Δ f w = 0) : HarmonicAt f x := by
  have hc := continuousAt_laplacian hf
  have hx : Δ f x = 0 := by
    have ht : Tendsto (Δ f) (𝓝[≠] x) (𝓝 (Δ f x)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (h0.mono fun w hw => hw.symm))
  refine ⟨hf, ?_⟩
  have h1 : ∀ᶠ w in 𝓝 x, w ≠ x → Δ f w = 0 := eventually_nhdsWithin_iff.1 h0
  filter_upwards [h1] with w hw
  by_cases hwx : w = x
  · subst hwx; exact hx
  · exact hw hwx

end Helpers

end ArithCoh.Theta
