module

public import RequestProject.Archimedean.ChartWeakHolomorphicRegularity
public import RequestProject.Archimedean.ChartSmoothCompactLocalization

/-!
# The local Cauchy representation of weakly holomorphic L2 functions

A fixed smooth compact kernel, agreeing with the Cauchy kernel between a small
observation region and the support of a cutoff derivative, represents the weak
function almost everywhere. Smoothness follows from convolution with this fixed
kernel. The limit is justified by the accepted L2 mollifier convergence and the
ordinary continuous L2 test pairing.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter Metric
open scoped Distributions ContDiff Topology Convolution

namespace ArithCoh.Archimedean

/-- The accepted right inverse and differentiation-under-convolution identity
also give the compactly supported left inverse. -/
theorem cauchyTransform_localDbar_leftInverse {f : ℂ → ℂ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) :
    cauchyTransform (localDbar f) = f := by
  rw [← cauchyTransform_localDbar_eq_transform hc hf]
  exact localDbar_cauchyTransform hc hf

/-- A bilinear test integral is an ordinary continuous L2 inner product. -/
theorem chartTest_mul_integral_eq_inner (u : ChartL2)
    (t : 𝓓((⊤ : Opens ℂ), ℂ)) :
    (∫ z, t z * u z) = inner ℂ (chartTestL2 (chartConj ⊤ t)) u := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_chartTestL2 (chartConj ⊤ t)] with z hz
  rw [hz]
  simp [chartConj_apply, RCLike.inner_apply, mul_comm]

/-- The fixed smooth test defining evaluation of a cutoff convolution. -/
def chartCutoffKernelTest (χ : 𝓓((⊤ : Opens ℂ), ℂ))
    (K : ℂ → ℂ) (hK : ContDiff ℝ ∞ K) (x : ℂ) :
    𝓓((⊤ : Opens ℂ), ℂ) :=
  ⟨fun y => K (x - y) * chartDbar ⊤ χ y,
    (hK.comp (contDiff_const.sub contDiff_id)).mul (chartDbar ⊤ χ).contDiff,
    (chartDbar ⊤ χ).hasCompactSupport.mul_left, subset_univ _⟩

/-- A globally smooth representative candidate, formed from a fixed compact
kernel and the genuine L2 function multiplied by the cutoff derivative. -/
def chartCutoffKernel (χ : 𝓓((⊤ : Opens ℂ), ℂ)) (K : ℂ → ℂ)
    (u : ℂ → ℂ) : ℂ → ℂ :=
  K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] (fun y => chartDbar ⊤ χ y * u y)

/-- Smoothness of the candidate uses only local integrability of the input. -/
theorem chartCutoffKernel_contDiff (χ : 𝓓((⊤ : Opens ℂ), ℂ))
    {K : ℂ → ℂ} (hK : ContDiff ℝ ∞ K) (hcK : HasCompactSupport K)
    (u : ChartL2) : ContDiff ℝ ∞ (chartCutoffKernel χ K u) := by
  have hint : Integrable (fun y => chartDbar ⊤ χ y * u y) volume := by
    simpa only [smul_eq_mul] using
      ((Lp.memLp u).locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2)).integrable_smul_left_of_hasCompactSupport
          (chartDbar ⊤ χ).contDiff.continuous (chartDbar ⊤ χ).hasCompactSupport
  exact hcK.contDiff_convolution_left _ hK hint.locallyIntegrable

/-- Evaluation of the candidate is a continuous L2 pairing against a genuine
compactly supported smooth test. -/
theorem chartCutoffKernel_eq_inner (χ : 𝓓((⊤ : Opens ℂ), ℂ))
    {K : ℂ → ℂ} (hK : ContDiff ℝ ∞ K) (u : ChartL2) (x : ℂ) :
    chartCutoffKernel χ K u x =
      inner ℂ (chartTestL2 (chartConj ⊤ (chartCutoffKernelTest χ K hK x))) u := by
  rw [← chartTest_mul_integral_eq_inner]
  unfold chartCutoffKernel
  rw [convolution_eq_swap]
  apply integral_congr_ae
  filter_upwards with y
  change K (x - y) * (chartDbar ⊤ χ y * u y) =
    (K (x - y) * chartDbar ⊤ χ y) * u y
  ring

/-- L2 convergence passes through the fixed cutoff-kernel formula at each
point, without any unproved singular-integral estimate. -/
theorem chartCutoffKernel_mollify_tendsto (χ : 𝓓((⊤ : Opens ℂ), ℂ))
    {K : ℂ → ℂ} (hK : ContDiff ℝ ∞ K) (u : ChartL2) (x : ℂ) :
    Tendsto (fun n => chartCutoffKernel χ K (chartMollify n u) x) atTop
      (𝓝 (chartCutoffKernel χ K u x)) := by
  have he (n : ℕ) : chartCutoffKernel χ K (chartMollify n u) =
      chartCutoffKernel χ K (chartMollifyL2 n u) := by
    apply convolution_congr _ Filter.EventuallyEq.rfl
    filter_upwards [(chartMollify_memLp n (Lp.memLp u)).coeFn_toLp] with y hy
    change chartDbar ⊤ χ y * chartMollify n u y =
      chartDbar ⊤ χ y * (chartMollifyL2 n u) y
    change (chartMollifyL2 n u) y = chartMollify n u y at hy
    rw [hy]
  simp_rw [he, chartCutoffKernel_eq_inner χ hK]
  exact tendsto_const_nhds.inner (chartMollifyL2_tendsto u)

/-- The actual mollifiers converge pointwise almost everywhere as well as in L2. -/
theorem chartMollify_ae_tendsto (u : ChartL2) :
    ∀ᵐ x ∂volume, Tendsto (fun n => chartMollify n u x) atTop (𝓝 (u x)) := by
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (EllipticPdes.tendsto_rOut_mollifier (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun n => EllipticPdes.rOut_mollifier_le_two_mul_rIn
      (by norm_num : (0 : ℝ) < 1) n)
    ((Lp.memLp u).locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2))

/-- The compactly supported Cauchy formula for a smooth function holomorphic
on the support of a cutoff. -/
theorem chartCutoffKernel_eq_of_dbar_eq_zero
    (χ : 𝓓((⊤ : Opens ℂ), ℂ)) {f K : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f)
    (hdf : ∀ y ∈ tsupport (χ : ℂ → ℂ), localDbar f y = 0)
    (x : ℂ) (hχx : χ x = 1)
    (hK : ∀ y ∈ tsupport (chartDbar ⊤ χ : ℂ → ℂ),
      K (x - y) = cauchyKernel (x - y)) :
    chartCutoffKernel χ K f x = f x := by
  let g : ℂ → ℂ := fun y => χ y * f y
  have hgc : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have hgs : ContDiff ℝ ∞ g := χ.contDiff.mul hf
  have hdg : localDbar g = fun y => chartDbar ⊤ χ y * f y := by
    funext y
    rw [localDbar_mul (χ.contDiff.differentiable (by simp) y)
      (hf.differentiable (by simp) y)]
    by_cases hy : χ y = 0
    · simp only [hy, zero_mul, add_zero, chartDbar_apply]
    · rw [hdf y (subset_tsupport _ hy), mul_zero, add_zero]
      rfl
  have hrep := congrFun (cauchyTransform_localDbar_leftInverse hgc
    (hgs.of_le (by simp))) x
  rw [hdg] at hrep
  have heq : chartCutoffKernel χ K f x =
      cauchyTransform (fun y => chartDbar ⊤ χ y * f y) x := by
    unfold chartCutoffKernel cauchyTransform
    rw [convolution_eq_swap, convolution_eq_swap]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : chartDbar ⊤ χ y = 0
    · simp only [ContinuousLinearMap.mul_apply', hy, zero_mul, mul_zero]
    · rw [ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply',
        hK y (subset_tsupport _ hy)]
  rw [heq, hrep]
  simp only [g, hχx, one_mul]

/-- Once the cutoff and the fixed off-support kernel are chosen, the local
weak equation produces an actual smooth almost-everywhere representative.
All hypotheses concern explicit smooth test data and support geometry. -/
theorem ChartWeaklyHolomorphicOn.ae_eq_smooth_cutoffKernel
    {u : ChartL2} {a : ℂ} {r R : ℝ}
    (h : ChartWeaklyHolomorphicOn u (ball a R)) (hrR : r < R)
    (χ : 𝓓((⊤ : Opens ℂ), ℂ))
    (hχsupport : tsupport (χ : ℂ → ℂ) ⊆ ball a r)
    {V : Set ℂ} (hχone : ∀ x ∈ V, χ x = 1)
    {K : ℂ → ℂ} (hK : ContDiff ℝ ∞ K) (hcK : HasCompactSupport K)
    (hKeq : ∀ x ∈ V, ∀ y ∈ tsupport (chartDbar ⊤ χ : ℂ → ℂ),
      K (x - y) = cauchyKernel (x - y)) :
    ContDiff ℝ ∞ (chartCutoffKernel χ K u) ∧
      (∀ᵐ x ∂volume, x ∈ V → chartCutoffKernel χ K u x = u x) := by
  refine ⟨chartCutoffKernel_contDiff χ hK hcK u, ?_⟩
  filter_upwards [chartMollify_ae_tendsto u] with x hx
  intro hxV
  have he : (fun n => chartCutoffKernel χ K (chartMollify n u) x) =ᶠ[atTop]
      (fun n => chartMollify n u x) := by
    filter_upwards [h.eventually_differentiableOn_mollify_ball hrR] with n hn
    apply chartCutoffKernel_eq_of_dbar_eq_zero χ (chartMollify_contDiff n (Lp.memLp u))
      ?_ x (hχone x hxV) (hKeq x hxV)
    intro y hy
    have hf := (hn y (hχsupport hy)).differentiableAt
      (isOpen_ball.mem_nhds (hχsupport hy))
    have hz := (localDbarForm_eq_zero_iff_differentiableAt
      ((chartMollify_contDiff n (Lp.memLp u)).differentiable (by simp) y)).mpr hf
    exact (form01_eq_zero_iff _).mp hz
  exact tendsto_nhds_unique (chartCutoffKernel_mollify_tendsto χ hK u x)
    (hx.congr' he.symm)

end ArithCoh.Archimedean
