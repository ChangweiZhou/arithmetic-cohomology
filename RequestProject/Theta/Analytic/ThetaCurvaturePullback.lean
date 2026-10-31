module

public import RequestProject.Theta.Analytic.ThetaCurvature

/-!
# T1-Θ input (p.397): the pullback of the curvature of `O(Θ)` along a holomorphic curve

For a holomorphic `L : ℂ → ℂ^g` near `0` with `θ(Z, L 0) ≠ 0`:

  `Δ_t log ‖1‖(L t)|_{t=0} = −2π (ᵗ(Re L′) Y⁻¹ (Re L′) + ᵗ(Im L′) Y⁻¹ (Im L′))`,  `L′ = L′(0)`,

i.e. the pullback of the curvature of Faltings' metric on `O(Θ)` is the pullback of the
translation-invariant form, evaluated on `L′(0)`. With `L` a local lift of the Abel–Jacobi map
(`L′ = (ω_j)_j`), this is the one-variable form of p.397's
"the pullback via φ of its curvature form is `Σ_j (Σ_k p_k^*ω_j) ∧ conj(Σ_k p_k^*ω_j)`".

* `laplacian_mul_at`: `Δ(uv) = u Δv + v Δu + 2 (∂₁u ∂₁v + ∂ᵢu ∂ᵢv)` for `C²` functions.
* `laplacian_im_mul_im`: for holomorphic `f, h`, `Δ(Im f · Im h) = 2 (Im f′ Im h′ + Re f′ Re h′)`.
* **`laplacian_log_thetaNorm_comp`**.
-/

@[expose] public noncomputable section

open Complex Matrix InnerProductSpace Filter
open scoped Laplacian Topology

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product rule for `Δ` at a point. -/
theorem laplacian_mul_at {u v : ℂ → ℝ} {x : ℂ} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) :
    Δ (fun t => u t * v t) x = u x * Δ v x + v x * Δ u x +
      2 * (fderiv ℝ u x 1 * fderiv ℝ v x 1 + fderiv ℝ u x I * fderiv ℝ v x I) := by
  have hu1 : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 2 u t := hu.eventually (by simp)
  have hv1 : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 2 v t := hv.eventually (by simp)
  have hev : fderiv ℝ (fun t => u t * v t) =ᶠ[𝓝 x]
      fun t => u t • fderiv ℝ v t + v t • fderiv ℝ u t := by
    filter_upwards [hu1, hv1] with t ht ht'
    exact fderiv_mul (ht.differentiableAt (by simp)) (ht'.differentiableAt (by simp))
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdv : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hD : HasFDerivAt (fun t => u t • fderiv ℝ v t + v t • fderiv ℝ u t)
      ((u x • fderiv ℝ (fderiv ℝ v) x + (fderiv ℝ u x).smulRight (fderiv ℝ v x)) +
        (v x • fderiv ℝ (fderiv ℝ u) x + (fderiv ℝ v x).smulRight (fderiv ℝ u x))) x :=
    ((hu.differentiableAt (by simp)).hasFDerivAt.smul hdv.hasFDerivAt).add
      ((hv.differentiableAt (by simp)).hasFDerivAt.smul hdu.hasFDerivAt)
  rw [laplacian_eq_iteratedFDeriv_complexPlane, laplacian_eq_iteratedFDeriv_complexPlane,
    laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hev.fderiv_eq, hD.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- For holomorphic `f, h` near `x`: `Δ(Im f · Im h)(x) = 2 (Im f′ Im h′ + Re f′ Re h′)`. -/
theorem laplacian_im_mul_im {f h : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hh : AnalyticAt ℂ h x) :
    Δ (fun t => (f t).im * (h t).im) x =
      2 * ((deriv f x).im * (deriv h x).im + (deriv f x).re * (deriv h x).re) := by
  have hfi := hf.harmonicAt_im
  have hhi := hh.harmonicAt_im
  rw [laplacian_mul_at hfi.1 hhi.1, hfi.2.self_of_nhds, hhi.2.self_of_nhds]
  have hdf : ∀ w, fderiv ℝ (fun t => (f t).im) x w = (w * deriv f x).im := by
    intro w
    have := (imCLM.hasFDerivAt.comp x
      (hf.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv
    rw [show (fun t => (f t).im) = imCLM ∘ f from rfl, this]
    simp
  have hdh : ∀ w, fderiv ℝ (fun t => (h t).im) x w = (w * deriv h x).im := by
    intro w
    have := (imCLM.hasFDerivAt.comp x
      (hh.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv
    rw [show (fun t => (h t).im) = imCLM ∘ h from rfl, this]
    simp
  simp only [hdf, hdh, Pi.zero_apply, mul_zero, add_zero, one_mul, I_mul_im]
  ring

/-- **The pullback of the θ-curvature along a holomorphic curve** (p.397, one variable): if `L` is
holomorphic near `0` and `θ(Z, L 0) ≠ 0`, then
`Δ_t log ‖1‖(L t)|₀ = −2π (ᵗ(Re L′) Y⁻¹ (Re L′) + ᵗ(Im L′) Y⁻¹ (Im L′))`. -/
theorem laplacian_log_thetaNorm_comp {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) {L : ℂ → ι → ℂ}
    (hL : AnalyticAt ℂ L 0) (hz : riemannTheta Ω (L 0) ≠ 0) :
    Δ (fun t : ℂ => Real.log (thetaNorm Ω (L t))) 0 =
      -2 * Real.pi * (thetaBil Ω (fun c => (deriv L 0 c).re) (fun c => (deriv L 0 c).re) +
        thetaBil Ω (fun c => (deriv L 0 c).im) (fun c => (deriv L 0 c).im)) := by
  have hLc : ∀ c, AnalyticAt ℂ (fun t => L t c) 0 := fun c =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) c).analyticAt _ |>.comp hL
  have hderiv : ∀ c, deriv (fun t => L t c) 0 = deriv L 0 c := fun c => by
    have := (hasDerivAt_pi.1 hL.differentiableAt.hasDerivAt) c
    exact this.deriv
  set θl : ℂ → ℂ := fun t => riemannTheta Ω (L t)
  have hθa : AnalyticAt ℂ θl 0 := by
    have hd : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ θl t := by
      filter_upwards [hL.eventually_analyticAt] with t ht
      exact (riemannTheta_differentiable hΩ.2 _).comp t ht.differentiableAt
    exact Complex.analyticAt_iff_eventually_differentiableAt.2 hd
  have hharm := hθa.harmonicAt_log_norm hz
  have hdet : 0 < (imMat Ω).det := hΩ.2.det_pos
  set c := Real.log ((imMat Ω).det ^ (1 / 4 : ℝ))
  set w : ℂ → ℝ := fun t => ∑ a, ∑ b, (imMat Ω)⁻¹ a b * ((L t a).im * (L t b).im)
  have hw_eq : ∀ t, thetaWeight Ω (L t) = w t := by
    intro t
    simp only [w, thetaWeight, imVec, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hev : (fun t : ℂ => Real.log (thetaNorm Ω (L t))) =ᶠ[𝓝 0]
      fun t : ℂ => (c + (-Real.pi) * w t) + Real.log ‖θl t‖ := by
    have hne : ∀ᶠ t in 𝓝 (0 : ℂ), θl t ≠ 0 := hθa.continuousAt.eventually_ne hz
    filter_upwards [hne] with t ht
    rw [thetaNorm, Real.log_mul (by positivity) (norm_ne_zero_iff.2 ht),
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, hw_eq]
  have hprod : ∀ a b, ContDiffAt ℝ 2 (fun t => (L t a).im * (L t b).im) 0 := fun a b =>
    (hLc a).harmonicAt_im.1.mul (hLc b).harmonicAt_im.1
  have hwc : ContDiffAt ℝ 2 w 0 :=
    ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => contDiffAt_const.mul (hprod a b)
  -- `Δ w` by linearity at the point
  have hlin : ∀ (s : Finset ι) (F : ι → ℂ → ℝ), (∀ a ∈ s, ContDiffAt ℝ 2 (F a) 0) →
      Δ (fun t => ∑ a ∈ s, F a t) 0 = ∑ a ∈ s, Δ (F a) 0 := by
    intro s F hF
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact laplacian_const_complex 0 0
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [show (fun t => F a t + ∑ b ∈ s, F b t) = F a + fun t => ∑ b ∈ s, F b t from rfl,
        (hF a (Finset.mem_insert_self a s)).laplacian_add
          (ContDiffAt.sum fun b hb => hF b (Finset.mem_insert_of_mem hb)),
        ih fun b hb => hF b (Finset.mem_insert_of_mem hb)]
  have hΔw : Δ w 0 = 2 * (thetaBil Ω (fun c => (deriv L 0 c).im) (fun c => (deriv L 0 c).im) +
      thetaBil Ω (fun c => (deriv L 0 c).re) (fun c => (deriv L 0 c).re)) := by
    simp only [w]
    rw [hlin _ _ fun a _ => ContDiffAt.sum fun b _ => contDiffAt_const.mul (hprod a b)]
    have hinner : ∀ a, Δ (fun t => ∑ b, (imMat Ω)⁻¹ a b * ((L t a).im * (L t b).im)) 0 =
        ∑ b, (imMat Ω)⁻¹ a b * Δ (fun t => (L t a).im * (L t b).im) 0 := by
      intro a
      rw [hlin _ _ fun b _ => contDiffAt_const.mul (hprod a b)]
      refine Finset.sum_congr rfl fun b _ => ?_
      have := laplacian_smul ((imMat Ω)⁻¹ a b) (hprod a b)
      simpa using this
    simp only [hinner, laplacian_im_mul_im (hLc _) (hLc _), hderiv, thetaBil, dotProduct, mulVec,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [(laplacian_congr_nhds hev).self_of_nhds]
  have h1 : ContDiffAt ℝ 2 (fun t => c + (-Real.pi) * w t) 0 :=
    contDiffAt_const.add (contDiffAt_const.mul hwc)
  rw [show (fun t : ℂ => (c + (-Real.pi) * w t) + Real.log ‖θl t‖) =
      (fun t => c + (-Real.pi) * w t) + (fun t => Real.log ‖θl t‖) from rfl,
    h1.laplacian_add hharm.1, hharm.2.self_of_nhds, Pi.zero_apply, add_zero]
  have h2 : ContDiffAt ℝ 2 (fun t => (-Real.pi) * w t) 0 := contDiffAt_const.mul hwc
  rw [show (fun t => c + (-Real.pi) * w t) = (fun _ => c) + (fun t => (-Real.pi) * w t) from rfl,
    contDiffAt_const.laplacian_add h2, laplacian_const_complex, zero_add]
  have := laplacian_smul (-Real.pi) hwc
  simp only [smul_eq_mul] at this
  rw [show (fun t => (-Real.pi) * w t) = (-Real.pi) • w from rfl, this, hΔw]
  ring

end ArithCoh.Theta
