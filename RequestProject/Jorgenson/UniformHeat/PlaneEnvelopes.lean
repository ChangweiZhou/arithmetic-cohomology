module

public import RequestProject.Jorgenson.UniformHeat.PlaneFamily
public import RequestProject.Archimedean.ChartCompactCutoffResidual
public import RequestProject.Archimedean.ChartSourceFrozenHeatKernelBound

/-!
# `u`-uniform Gaussian envelopes of the frozen chart kernels

For a `PlaneFamily` `A u`, the frozen source kernel and the compact-cutoff residual kernel of
`A u` satisfy Gaussian bounds whose constants do not depend on `u ∈ [0,1]`. These are uniform
versions of `exists_chartSourceFrozenHeatKernel_gaussian_bound` and
`exists_chartCompactResidualKernel_gaussian_bound`.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean.UniformHeat

open ArithCoh.Archimedean

set_option synthInstance.maxHeartbeats 400000

variable {Ω : Opens ℂ} (F : PlaneFamily Ω)

/-- Uniform Gaussian bound for the frozen source kernel. -/
theorem exists_uniform_sourceFrozen_gaussian_bound
    (ψ χ : 𝓓(Ω, ℝ)) (hψ : ∀ x, ‖ψ x‖ ≤ 1) (hχ : ∀ x, ‖χ x‖ ≤ 1) :
    ∃ B > 0, ∃ c > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t > 0, ∀ x y,
      ‖(chartSourceFrozenHeatKernel (F.A u) ψ χ t x y : ℂ)‖ ≤
        B * chartFrozenHeatGaussian c t (x - y) := by
  obtain ⟨α, hα, β, hαβ, hb⟩ :=
    F.exists_uniform_range χ.hasCompactSupport.isCompact χ.tsupport_subset
  have hβ : 0 < β := hα.trans_le hαβ
  refine ⟨β / α + 1, by positivity, α, hα, ?_⟩
  intro u hu t ht x y
  by_cases hy : y ∈ tsupport χ
  · have ha : 0 < F.A u y := hα.trans_le (hb u hu y hy).1
    have hg := chartFrozenHeatGaussian_nonneg ha ht (x - y)
    have hcut : ‖ψ x‖ * ‖χ y‖ ≤ 1 :=
      (mul_le_mul (hψ x) (hχ y) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    calc
      _ = (‖ψ x‖ * ‖χ y‖) * chartFrozenHeatGaussian (F.A u y) t (x - y) := by
        rw [Complex.norm_real]
        simp only [chartSourceFrozenHeatKernel, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg hg]
      _ ≤ chartFrozenHeatGaussian (F.A u y) t (x - y) := mul_le_of_le_one_left hg hcut
      _ ≤ (β / α) * chartFrozenHeatGaussian α t (x - y) :=
        chartFrozenHeatGaussian_mono_bound hα ht (hb u hu y hy).1 (hb u hu y hy).2 (x - y)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith)
        (chartFrozenHeatGaussian_nonneg hα ht (x - y))
  · rw [chartSourceFrozenHeatKernel_source_zero (F.A u) ψ χ t x hy, Complex.ofReal_zero,
      norm_zero]
    exact mul_nonneg (by positivity) (chartFrozenHeatGaussian_nonneg hα ht (x - y))

/-- The Wirtinger term `∂(H ∂̄θ)` vanishes off the support of `θ`. -/
theorem chartLocalDpartial_lineDbar_eq_zero (H : ℂ → ℝ) (θ : ℂ → ℂ) {x : ℂ}
    (hx : x ∉ tsupport θ) :
    chartLocalDpartial (fun z => (H z : ℂ) * localDbar θ z) x = 0 := by
  have hθ : θ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hloc : (fun z => (H z : ℂ) * localDbar θ z) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hθ.eventually_nhds] with z hz
    have hf : fderiv ℝ θ z = 0 := by
      rw [(show θ =ᶠ[𝓝 z] 0 from hz).fderiv_eq]
      simp
    simp [localDbar, hf, dbarCoefficient]
  unfold chartLocalDpartial
  rw [hloc.fderiv_eq]
  simp

/-- Uniform Lipschitz bound for the family on a compact subset of `Ω`. -/
theorem exists_uniform_lipschitz {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ Ω) :
    ∃ M > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, ∀ y ∈ S, ‖F.A u x - F.A u y‖ ≤ M * ‖x - y‖ := by
  let ψ := chartCompactTargetCutoff Ω S hS hsub
  let G : ℝ × ℂ → ℝ := fun p => ψ p.2 * F.A p.1 p.2
  have hGs : ContDiffOn ℝ ∞ G (univ ×ˢ (Ω : Set ℂ)) :=
    (ψ.contDiff.comp_contDiffOn contDiffOn_snd).mul F.joint
  have hJ := contDiffOn_pderiv (PlaneFamily.isOpen_dom Ω) hGs
  have hsubψ : Icc (0 : ℝ) 1 ×ˢ tsupport ψ ⊆ univ ×ˢ (Ω : Set ℂ) :=
    prod_mono (subset_univ _) ψ.tsupport_subset
  obtain ⟨B, hB⟩ := exists_bound_Icc_prod hJ.continuousOn.norm ψ.hasCompactSupport.isCompact hsubψ
  refine ⟨max B 1, zero_lt_one.trans_le (le_max_right B 1), ?_⟩
  intro u hu x hx y hy
  let Fu : ℂ → ℝ := fun z => ψ z * F.A u z
  have hFd : ContDiff ℝ ∞ Fu := chartCutoffMetric_contDiff ψ (F.smooth u)
  have hder : ∀ z, ‖fderiv ℝ Fu z‖ ≤ max B 1 := by
    intro z
    by_cases hz : z ∈ tsupport ψ
    · exact (hB u hu z hz).trans (le_max_left _ _)
    · have h0 : Fu =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
        change ψ w * F.A u w = 0
        rw [show ψ w = 0 from hw, zero_mul]
      rw [h0.fderiv_eq]
      simpa using zero_le_one.trans (le_max_right B 1)
  have hmean : ‖Fu x - Fu y‖ ≤ max B 1 * ‖x - y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ (univ : Set ℂ)) => hFd.differentiable (by simp) z)
      (fun z _ => hder z) (convex_univ : Convex ℝ (univ : Set ℂ)) (mem_univ y) (mem_univ x)
  have hFx : Fu x = F.A u x := by
    change chartCompactTargetCutoff Ω S hS hsub x * F.A u x = F.A u x
    rw [chartCompactTargetCutoff_eq_one Ω S hS hsub hx, one_mul]
  have hFy : Fu y = F.A u y := by
    change chartCompactTargetCutoff Ω S hS hsub y * F.A u y = F.A u y
    rw [chartCompactTargetCutoff_eq_one Ω S hS hsub hy, one_mul]
  simpa only [hFx, hFy] using hmean

/-- Uniform version of `exists_chartCompactResidualCoefficientBounds`. -/
theorem exists_uniform_residualCoefficientBounds
    (H : ℂ → ℝ) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ x ∈ Ω, 0 < H x)
    (θ : 𝓓(Ω, ℂ)) {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ Ω) :
    ∃ α > 0, ∃ M > 0, ∀ u ∈ Icc (0 : ℝ) 1,
      ChartCompactResidualCoefficientBounds (F.A u) H θ S α M := by
  -- the reference member `u = 0`
  obtain ⟨α₀, hα₀, M₀, hM₀, hb₀⟩ := exists_chartCompactResidualCoefficientBounds (F.A 0) H
    (F.smooth 0) hH (F.pos 0 ⟨le_rfl, zero_le_one⟩) hHpos θ hS hsub
  let S' := S ∪ tsupport θ
  have hS' : IsCompact S' := hS.union θ.hasCompactSupport.isCompact
  have hsub' : S' ⊆ Ω := union_subset hsub θ.tsupport_subset
  obtain ⟨α, hα, β, hαβ, hrange⟩ := F.exists_uniform_range hS' hsub'
  obtain ⟨Lp, hLp, hLip⟩ := exists_uniform_lipschitz F hS hsub
  have hβ : 0 < β := hα.trans_le hαβ
  let M : ℝ := M₀ + β + α⁻¹ + Lp + β / α * M₀
  have hM : 0 < M := by dsimp [M]; positivity
  have h1 : 0 ≤ β / α * M₀ := by positivity
  have hM₀M : M₀ ≤ M := by dsimp [M]; linarith [inv_pos.2 hα]
  have hβM : β ≤ M := by dsimp [M]; linarith [inv_pos.2 hα]
  have hαM : α⁻¹ ≤ M := by dsimp [M]; linarith [inv_pos.2 hα]
  have hLM : Lp ≤ M := by dsimp [M]; linarith [inv_pos.2 hα]
  have hrM : β / α * M₀ ≤ M := by dsimp [M]; linarith [inv_pos.2 hα]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨α, hα, M, hM, fun u hu => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun x hx => (hrange u hu x (Or.inl hx)).1
  · exact fun x hx => (hrange u hu x (Or.inl hx)).2.trans hβM
  · intro x hx
    have ha := hα.trans_le (hrange u hu x (Or.inl hx)).1
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact (inv_anti₀ hα (hrange u hu x (Or.inl hx)).1).trans hαM
  · exact fun x hx => (hb₀.logDerivative_upper x hx).trans hM₀M
  · intro x hx y hy
    exact (hLip u hu x hx y hy).trans (mul_le_mul_of_nonneg_right hLM (norm_nonneg _))
  · exact fun x => (hb₀.cutoff_upper x).trans hM₀M
  · intro x
    by_cases hx : x ∈ tsupport (θ : ℂ → ℂ)
    · have hxS : x ∈ S' := Or.inr hx
      have hau := hα.trans_le (hrange u hu x hxS).1
      have ha0 := hα.trans_le (hrange 0 h0 x hxS).1
      have hHx := hHpos x (θ.tsupport_subset hx)
      have heq : chartWeightedLaplacianCoefficient (F.A u) H θ x =
          ((F.A 0 x / F.A u x : ℝ) : ℂ) * chartWeightedLaplacianCoefficient (F.A 0) H θ x := by
        unfold chartWeightedLaplacianCoefficient
        have h1 : (F.A u x : ℂ) ≠ 0 := by exact_mod_cast hau.ne'
        have h2 : (F.A 0 x : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
        have h3 : (H x : ℂ) ≠ 0 := by exact_mod_cast hHx.ne'
        push_cast
        field_simp
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg ha0.le hau.le)]
      calc
        _ ≤ (β / α) * M₀ := mul_le_mul
            (div_le_div₀ hβ.le (hrange 0 h0 x hxS).2 hα (hrange u hu x hxS).1)
            (hb₀.laplacian_upper x) (norm_nonneg _) (by positivity)
        _ ≤ M := hrM
    · unfold chartWeightedLaplacianCoefficient
      rw [chartLocalDpartial_lineDbar_eq_zero H θ hx, mul_zero, neg_zero, norm_zero]
      exact hM.le
  · exact fun x => (hb₀.partial_upper x).trans hM₀M
  · exact fun x => (hb₀.dbar_upper x).trans hM₀M

/-- Uniform version of `exists_chartCompactCutoffResidual_gaussian_bound`. -/
theorem exists_uniform_cutoffResidual_gaussian_bound
    (H : ℂ → ℝ) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ x ∈ Ω, 0 < H x)
    (θ : 𝓓(Ω, ℂ)) {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ Ω) :
    ∃ B > 0, ∃ c > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t > 0, ∀ x ∈ S, ∀ y ∈ S,
      ‖((F.A u y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual (F.A u) H θ t x y‖ ≤
        B * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian c t (x - y) := by
  obtain ⟨α, hα, M, hM, hball⟩ :=
    exists_uniform_residualCoefficientBounds F H hH hHpos θ hS hsub
  let C : ℝ := (M + (3 * M ^ 3 + M ^ 4) + M ^ 4) *
    (2 * M / α * chartHeatGaussianPolynomialConstant α 3)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (chartHeatGaussianPolynomialConstant_nonneg hα 3))
  refine ⟨C + 1, by positivity, α / 2, half_pos hα, ?_⟩
  intro u hu t ht x hx y hy
  have hb := hball u hu
  have hApos : ∀ z ∈ Ω, 0 < F.A u z := F.pos u hu
  have hraw := chartCutoffFrozenHeatResidual_density_norm_le (F.A u) H θ ht hM.le x y
    (hApos x (hsub hx)) (hHpos x (hsub hx))
    (hApos y (hsub hy)) (hHpos y (hsub hy))
    (hH.contDiffAt (Ω.isOpen.mem_nhds (hsub hx)))
    (hb.inverse_upper x hx) (hb.metric_upper y hy) (hb.metric_lipschitz x hx y hy)
    (hb.logDerivative_upper x hx) (hb.cutoff_upper x) (hb.laplacian_upper x)
    (hb.partial_upper x) (hb.dbar_upper x)
  have habsorb := chartFrozenHeatGaussian_residual_polynomial_bound hα ht
    (hb.metric_lower y hy) (hb.metric_upper y hy)
    hM.le (show 0 ≤ 3 * M ^ 3 + M ^ 4 by positivity)
    (show 0 ≤ M ^ 4 by positivity) (x - y)
  have hnonneg := chartFrozenHeatGaussian_nonneg (half_pos hα) ht (x - y)
  exact (hraw.trans habsorb).trans (by
    change C * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian (α / 2) t (x - y) ≤ _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hnonneg)

/-- Uniform version of `exists_chartCompactResidualKernel_gaussian_bound`. -/
theorem exists_uniform_compactResidualKernel_gaussian_bound
    (H : ℂ → ℝ) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ x ∈ Ω, 0 < H x)
    (θ χ : 𝓓(Ω, ℂ)) (hχ : ∀ y, ‖χ y‖ ≤ 1) :
    ∃ B > 0, ∃ c > 0, ∀ u (hu : u ∈ Icc (0 : ℝ) 1), ∀ t > 0, ∀ x y,
      ‖chartCompactResidualKernel (F.A u) H (F.smooth u) hH (F.pos u hu) hHpos θ χ t x y‖ ≤
        B * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian c t (x - y) := by
  let S := tsupport θ ∪ tsupport χ
  have hS : IsCompact S := θ.hasCompactSupport.union χ.hasCompactSupport
  have hsub : S ⊆ Ω := union_subset θ.tsupport_subset χ.tsupport_subset
  obtain ⟨B, hB, c, hc, hb⟩ :=
    exists_uniform_cutoffResidual_gaussian_bound F H hH hHpos θ hS hsub
  refine ⟨B, hB, c, hc, ?_⟩
  intro u hu t ht x y
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · rw [chartCompactResidualKernel_pos _ H _ hH _ hHpos θ χ ht x y, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ y)).trans (hb u hu t ht x hx y hy)
    · have hyχ : y ∉ tsupport χ := fun h => hy (Or.inr h)
      rw [chartCompactResidualKernel_source_zero _ H _ hH _ hHpos θ χ t x hyχ, norm_zero]
      exact mul_nonneg (mul_nonneg hB.le (by positivity))
        (chartFrozenHeatGaussian_nonneg hc ht (x - y))
  · have hxθ : x ∉ tsupport θ := fun h => hx (Or.inl h)
    rw [chartCompactResidualKernel_target_zero _ H _ hH _ hHpos θ χ t hxθ y, norm_zero]
    exact mul_nonneg (mul_nonneg hB.le (by positivity))
      (chartFrozenHeatGaussian_nonneg hc ht (x - y))

end ArithCoh.Archimedean.UniformHeat
