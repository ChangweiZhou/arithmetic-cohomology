module

public import RequestProject.Archimedean.ChartDbarWeakCommutation
public import RequestProject.Archimedean.ChartDbarKernel
public import RequestProject.Archimedean.ChartCauchyRightInverse

/-!
# Local weak holomorphicity and genuine smooth mollifications

The local weak equation tests only functions whose compact support lies in the
specified open chart. The first regularity step differentiates the actual
convolution using reflected test functions; complex differentiability of every
interior mollification is a conclusion of the weak equation.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter Metric
open scoped Distributions ContDiff Topology Convolution

namespace ArithCoh.Archimedean

/-- The actual homogeneous distributional Cauchy--Riemann equation on a set.
Only tests compactly supported inside the set are required. -/
def ChartWeaklyHolomorphicOn (u : ChartL2) (U : Set ℂ) : Prop :=
  ∀ t : 𝓓((⊤ : Opens ℂ), ℂ), tsupport (t : ℂ → ℂ) ⊆ U →
    (∫ z, u z * localDbar t z) = 0

theorem ChartWeaklyHolomorphicOn.mono {u : ChartL2} {U V : Set ℂ}
    (h : ChartWeaklyHolomorphicOn u U) (hVU : V ⊆ U) :
    ChartWeaklyHolomorphicOn u V :=
  fun t ht => h t (ht.trans hVU)

/-- The accepted global Hermitian weak identity implies the local equation. -/
theorem ChartHasWeakDbar.weaklyHolomorphicOn {u : ChartL2}
    (h : ChartHasWeakDbar u 0) (U : Set ℂ) : ChartWeaklyHolomorphicOn u U := by
  intro t _
  have he := h.integral t
  have hz : (∫ z, (0 : ChartL2) z * t z) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with z hz
    simp only [hz, Pi.zero_apply, zero_mul]
  rw [hz] at he
  exact neg_eq_zero.mp he.symm

/-- Reflecting a smooth test gives the local weak differentiation identity. -/
theorem ChartWeaklyHolomorphicOn.convolution_dbar_eq_zero {u : ChartL2}
    {U : Set ℂ} (h : ChartWeaklyHolomorphicOn u U)
    (t : 𝓓((⊤ : Opens ℂ), ℂ)) (x : ℂ)
    (ht : tsupport (chartReflectedTest t x : ℂ → ℂ) ⊆ U) :
    localDbar ((u : ℂ → ℂ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] t) x = 0 := by
  have he := h (chartReflectedTest t x) ht
  simp only [chartReflectedTest_dbar, mul_neg, integral_neg] at he
  rw [localDbar_convolution_test]
  exact neg_eq_zero.mp he

/-- The reflected mollifier really is supported in the closed disk around its
convolution evaluation point. -/
theorem chartReflectedMollifierTest_tsupport_subset (n : ℕ) (x : ℂ) :
    tsupport (chartReflectedTest (chartMollifierTest n) x : ℂ → ℂ) ⊆
      closedBall x (chartMollifier n).rOut := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have hy' : x - y ∈ Function.support ((chartMollifier n).normed volume) := by
    change ((chartMollifier n).normed volume (x - y) : ℂ) ≠ 0 at hy
    exact fun he => hy (by rw [he, Complex.ofReal_zero])
  rw [(chartMollifier n).support_normed_eq] at hy'
  have hd : dist y x < (chartMollifier n).rOut := by
    simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero, norm_sub_rev] using hy'
  exact mem_closedBall.mpr hd.le

/-- The actual mollification has zero dbar wherever its closed kernel disk
stays inside the region on which the original distribution is holomorphic. -/
theorem ChartWeaklyHolomorphicOn.mollify_dbar_eq_zero {u : ChartL2}
    {U : Set ℂ} (h : ChartWeaklyHolomorphicOn u U) (n : ℕ) (x : ℂ)
    (hx : closedBall x (chartMollifier n).rOut ⊆ U) :
    localDbar (chartMollify n u) x = 0 := by
  rw [chartMollify_eq_convolution_test]
  exact h.convolution_dbar_eq_zero (chartMollifierTest n) x
    ((chartReflectedMollifierTest_tsupport_subset n x).trans hx)

/-- Holomorphicity of an interior mollification is derived from the local
weak equation and real smoothness, with no regularity hypothesis on `u`. -/
theorem ChartWeaklyHolomorphicOn.differentiableAt_mollify {u : ChartL2}
    {U : Set ℂ} (h : ChartWeaklyHolomorphicOn u U) (n : ℕ) (x : ℂ)
    (hx : closedBall x (chartMollifier n).rOut ⊆ U) :
    DifferentiableAt ℂ (chartMollify n u) x := by
  apply (localDbarForm_eq_zero_iff_differentiableAt
    ((chartMollify_contDiff n (Lp.memLp u)).differentiable (by simp) x)).mp
  exact (form01_eq_zero_iff _).mpr (h.mollify_dbar_eq_zero n x hx)

/-- Every sufficiently small genuine mollification is holomorphic on a
strictly smaller disk. -/
theorem ChartWeaklyHolomorphicOn.differentiableOn_mollify_ball {u : ChartL2}
    {a : ℂ} {r R : ℝ} (h : ChartWeaklyHolomorphicOn u (ball a R))
    (n : ℕ) (hn : (chartMollifier n).rOut ≤ R - r) :
    DifferentiableOn ℂ (chartMollify n u) (ball a r) := by
  intro x hx
  apply (h.differentiableAt_mollify n x ?_).differentiableWithinAt
  intro y hy
  apply mem_ball.mpr
  have hxy : dist y x ≤ (chartMollifier n).rOut := mem_closedBall.mp hy
  have hxa : dist x a < r := mem_ball.mp hx
  exact lt_of_le_of_lt (dist_triangle y x a) (by linarith)

/-- On each strictly smaller disk the mollifications are eventually genuine
holomorphic functions. -/
theorem ChartWeaklyHolomorphicOn.eventually_differentiableOn_mollify_ball
    {u : ChartL2} {a : ℂ} {r R : ℝ}
    (h : ChartWeaklyHolomorphicOn u (ball a R)) (hrR : r < R) :
    ∀ᶠ n in atTop, DifferentiableOn ℂ (chartMollify n u) (ball a r) := by
  have hn : ∀ᶠ n in atTop, (chartMollifier n).rOut < R - r :=
    (EllipticPdes.tendsto_rOut_mollifier (by norm_num : (0 : ℝ) < 1)).eventually
      (Iio_mem_nhds (sub_pos.mpr hrR))
  filter_upwards [hn] with n hn
  exact h.differentiableOn_mollify_ball n hn.le

/-- These very same holomorphic approximants converge in the actual ambient
L2 norm to the original weak function. -/
theorem ChartWeaklyHolomorphicOn.holomorphic_mollification_approximation
    {u : ChartL2} {a : ℂ} {r R : ℝ}
    (h : ChartWeaklyHolomorphicOn u (ball a R)) (hrR : r < R) :
    (∀ᶠ n in atTop, DifferentiableOn ℂ (chartMollify n u) (ball a r)) ∧
      Tendsto (fun n => chartMollifyL2 n u) atTop (𝓝 u) :=
  ⟨h.eventually_differentiableOn_mollify_ball hrR, chartMollifyL2_tendsto u⟩

end ArithCoh.Archimedean
