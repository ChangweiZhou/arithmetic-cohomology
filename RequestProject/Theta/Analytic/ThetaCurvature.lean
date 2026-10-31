module

public import RequestProject.Theta.Analytic.ThetaMetric
public import RequestProject.Theta.Analytic.Holomorphic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# D02: the curvature of Faltings' metric on `O(Θ)` is translation-invariant (p.401)

`‖1‖(x + iy) = det(Y)^{1/4} exp(−π ᵗyY⁻¹y) |θ(Z, x + iy)|` (`thetaNorm`). Off `Θ`, the curvature
`−∂∂̄ log ‖1‖²` is a `(1,1)`-form; it is determined by its values on the complex lines, i.e. by
the Laplacians `Δ_t log ‖1‖(z + t u)` at `t = 0` (`Δ_t = ∂²_{Re t} + ∂²_{Im t} = 4 ∂_t ∂̄_t`).

* `laplacian_mul_affine`: `Δ((α₁ + L₁ t)(α₂ + L₂ t)) = 2 (L₁ 1 · L₂ 1 + L₁ i · L₂ i)`.
* `laplacian_thetaWeight_line`: `Δ_t (ᵗy Y⁻¹ y)(z + t u) = 2 (ᵗ(Im u) Y⁻¹ (Im u) + ᵗ(Re u) Y⁻¹ (Re u))`.
* **`laplacian_log_thetaNorm_line`**: if `θ(Z, z) ≠ 0`, then
  `Δ_t log ‖1‖(z + t u)|_{t=0} = −2π (ᵗ(Re u) Y⁻¹ (Re u) + ᵗ(Im u) Y⁻¹ (Im u))`.
  The right side does not depend on `z`: the curvature is translation-invariant, and it is the
  constant form `π Σ (Y⁻¹)_{jk} dz_j ∧ dz̄_k` up to the normalisation of `∂∂̄`. (`log |θ|` is
  harmonic on every line off `Θ`: Mathlib's `AnalyticAt.harmonicAt_log_norm`.)
-/

@[expose] public noncomputable section

open Complex Matrix InnerProductSpace
open scoped Laplacian

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem laplacian_const_complex (c : ℝ) (x : ℂ) : Δ (fun _ : ℂ => c) x = 0 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_const_of_ne]

/-- `Δ((α₁ + L₁ t)(α₂ + L₂ t)) = 2 (L₁ 1 · L₂ 1 + L₁ i · L₂ i)`. -/
theorem laplacian_mul_affine (L₁ L₂ : ℂ →L[ℝ] ℝ) (α₁ α₂ : ℝ) (x : ℂ) :
    Δ (fun t => (α₁ + L₁ t) * (α₂ + L₂ t)) x = 2 * (L₁ 1 * L₂ 1 + L₁ I * L₂ I) := by
  have hD : ∀ t, HasFDerivAt (fun t => (α₁ + L₁ t) * (α₂ + L₂ t))
      ((α₁ + L₁ t) • L₂ + (α₂ + L₂ t) • L₁) t := fun t =>
    (L₁.hasFDerivAt.const_add α₁).mul (L₂.hasFDerivAt.const_add α₂)
  have hDf : fderiv ℝ (fun t => (α₁ + L₁ t) * (α₂ + L₂ t)) =
      fun t => (α₁ + L₁ t) • L₂ + (α₂ + L₂ t) • L₁ := funext fun t => (hD t).fderiv
  have hD2 : HasFDerivAt (fun t => (α₁ + L₁ t) • L₂ + (α₂ + L₂ t) • L₁)
      (L₁.smulRight L₂ + L₂.smulRight L₁) x :=
    ((L₁.hasFDerivAt.const_add α₁).smul_const L₂).add
      ((L₂.hasFDerivAt.const_add α₂).smul_const L₁)
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hDf, hD2.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem contDiff_mul_affine (L₁ L₂ : ℂ →L[ℝ] ℝ) (α₁ α₂ : ℝ) :
    ContDiff ℝ 2 (fun t => (α₁ + L₁ t) * (α₂ + L₂ t)) :=
  (contDiff_const.add L₁.contDiff).mul (contDiff_const.add L₂.contDiff)

/-- Linearity of `Δ` on finite sums of `C²` functions. -/
theorem laplacian_finset_sum {β : Type*} (s : Finset β) (f : β → ℂ → ℝ) (x : ℂ)
    (hf : ∀ b ∈ s, ContDiff ℝ 2 (f b)) :
    Δ (fun t => ∑ b ∈ s, f b t) x = ∑ b ∈ s, Δ (f b) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact laplacian_const_complex 0 x
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 : ContDiffAt ℝ 2 (f a) x := (hf a (Finset.mem_insert_self a s)).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun t => ∑ b ∈ s, f b t) x :=
      (ContDiff.sum fun b hb => hf b (Finset.mem_insert_of_mem hb)).contDiffAt
    have := h1.laplacian_add h2
    rw [show (fun t => f a t + ∑ b ∈ s, f b t) = f a + fun t => ∑ b ∈ s, f b t from rfl, this,
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

theorem laplacian_smul_real (c : ℝ) {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℂ) :
    Δ (fun t => c * f t) x = c * Δ f x := by
  have := laplacian_smul c hf.contDiffAt (x := x)
  simpa using this

/-- The real linear form `t ↦ Im (t · w)`. -/
def imMulCLM (w : ℂ) : ℂ →L[ℝ] ℝ := w.im • reCLM + w.re • imCLM

theorem imMulCLM_apply (w t : ℂ) : imMulCLM w t = (t * w).im := by
  simp [imMulCLM, mul_im]; ring

/-- The bilinear form `ᵗa Y⁻¹ b`. -/
def thetaBil (Ω : Matrix ι ι ℂ) (a b : ι → ℝ) : ℝ := a ⬝ᵥ ((imMat Ω)⁻¹ *ᵥ b)

theorem thetaWeight_line (Ω : Matrix ι ι ℂ) (z u : ι → ℂ) (t : ℂ) :
    thetaWeight Ω (z + t • u) = ∑ c, ∑ d, (imMat Ω)⁻¹ c d *
      (((z c).im + imMulCLM (u c) t) * ((z d).im + imMulCLM (u d) t)) := by
  simp only [thetaWeight, imVec, dotProduct, mulVec, Finset.mul_sum, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, add_im, imMulCLM_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- `Δ_t (ᵗy Y⁻¹ y)(z + t u) = 2 (ᵗ(Im u) Y⁻¹ (Im u) + ᵗ(Re u) Y⁻¹ (Re u))`. -/
theorem laplacian_thetaWeight_line (Ω : Matrix ι ι ℂ) (z u : ι → ℂ) (x : ℂ) :
    Δ (fun t : ℂ => thetaWeight Ω (z + t • u)) x =
      2 * (thetaBil Ω (fun c => (u c).im) (fun c => (u c).im) +
        thetaBil Ω (fun c => (u c).re) (fun c => (u c).re)) := by
  simp_rw [thetaWeight_line]
  rw [laplacian_finset_sum _ _ _ fun c _ => ContDiff.sum fun d _ =>
    contDiff_const.mul (contDiff_mul_affine _ _ _ _)]
  simp_rw [laplacian_finset_sum _ _ _ fun d _ => contDiff_const.mul (contDiff_mul_affine _ _ _ _)]
  simp_rw [laplacian_smul_real _ (contDiff_mul_affine _ _ _ _), laplacian_mul_affine]
  simp only [thetaBil, dotProduct, mulVec, imMulCLM_apply, one_mul, I_mul_im, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
    ring

/-- **D02, curvature**: off `Θ`, the line Laplacian of `log ‖1‖` is the constant
`−2π (ᵗ(Re u) Y⁻¹ (Re u) + ᵗ(Im u) Y⁻¹ (Im u))`; in particular it does not depend on the point:
the curvature of Faltings' metric on `O(Θ)` is translation-invariant. -/
theorem laplacian_log_thetaNorm_line {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) {z : ι → ℂ}
    (hz : riemannTheta Ω z ≠ 0) (u : ι → ℂ) :
    Δ (fun t : ℂ => Real.log (thetaNorm Ω (z + t • u))) 0 =
      -2 * Real.pi * (thetaBil Ω (fun c => (u c).re) (fun c => (u c).re) +
        thetaBil Ω (fun c => (u c).im) (fun c => (u c).im)) := by
  set θl : ℂ → ℂ := fun t => riemannTheta Ω (z + t • u)
  have hθd : Differentiable ℂ θl := riemannTheta_differentiable_line hΩ.2 z u
  have hθ0 : θl 0 ≠ 0 := by simpa [θl] using hz
  have hharm := (hθd.analyticAt 0).harmonicAt_log_norm hθ0
  have hdet : 0 < (imMat Ω).det := hΩ.2.det_pos
  set c := Real.log ((imMat Ω).det ^ (1 / 4 : ℝ))
  -- near `0`, `log ‖1‖ = c − π · weight + log |θ|`
  have hev : (fun t : ℂ => Real.log (thetaNorm Ω (z + t • u))) =ᶠ[nhds 0]
      fun t : ℂ => (c + (-Real.pi) * thetaWeight Ω (z + t • u)) + Real.log ‖θl t‖ := by
    have hne : ∀ᶠ t in nhds (0 : ℂ), θl t ≠ 0 :=
      hθd.continuous.continuousAt.eventually_ne hθ0
    filter_upwards [hne] with t ht
    rw [thetaNorm, Real.log_mul (by positivity) (norm_ne_zero_iff.2 ht),
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hw : ContDiff ℝ 2 fun t : ℂ => thetaWeight Ω (z + t • u) := by
    simp_rw [thetaWeight_line]
    exact ContDiff.sum fun c _ => ContDiff.sum fun d _ =>
      contDiff_const.mul (contDiff_mul_affine _ _ _ _)
  rw [(laplacian_congr_nhds hev).self_of_nhds]
  have h1 : ContDiffAt ℝ 2 (fun t : ℂ => c + (-Real.pi) * thetaWeight Ω (z + t • u)) 0 :=
    (contDiff_const.add (contDiff_const.mul hw)).contDiffAt
  rw [show (fun t : ℂ => (c + (-Real.pi) * thetaWeight Ω (z + t • u)) + Real.log ‖θl t‖) =
      (fun t : ℂ => c + (-Real.pi) * thetaWeight Ω (z + t • u)) + (fun t => Real.log ‖θl t‖)
      from rfl, h1.laplacian_add hharm.1, hharm.2.self_of_nhds, Pi.zero_apply, add_zero]
  have h2 : ContDiffAt ℝ 2 (fun t : ℂ => (-Real.pi) * thetaWeight Ω (z + t • u)) 0 :=
    (contDiff_const.mul hw).contDiffAt
  rw [show (fun t : ℂ => c + (-Real.pi) * thetaWeight Ω (z + t • u)) =
      (fun _ => c) + (fun t : ℂ => (-Real.pi) * thetaWeight Ω (z + t • u)) from rfl,
    contDiffAt_const.laplacian_add h2, laplacian_const_complex, zero_add,
    laplacian_smul_real _ hw, laplacian_thetaWeight_line]
  ring

end ArithCoh.Theta
