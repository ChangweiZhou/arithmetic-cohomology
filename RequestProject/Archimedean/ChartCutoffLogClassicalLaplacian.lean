module

public import RequestProject.Archimedean.ChartCutoffNegLogSmoothGerm
public import RequestProject.Archimedean.ChartLogTestProductCalculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# The literal classical Laplacian of the cutoff logarithm

The actual real Hessian trace is identified with Mathlib's Euclidean
Laplacian. Analytic logarithmic harmonicity and a genuine compact smooth
logarithm germ then specialize the already proved test-product calculation.
No weak-to-classical implication or assumed differential equation is used.
-/

@[expose] public noncomputable section

open Complex Set Filter TopologicalSpace InnerProductSpace Metric
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

/-- Both definitions are the same actual real Hessian trace in the basis 1, I. -/
theorem chartClassical_laplacian_eq_mathlib (f : ℂ → ℂ) (z : ℂ) :
    localEuclideanLaplacian f z = Laplacian.laplacian f z := by
  simp [localEuclideanLaplacian,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]

/-- Equality of germs suffices for the literal second derivative. -/
theorem chartClassical_laplacian_congr {f g : ℂ → ℂ} {z : ℂ}
    (h : f =ᶠ[𝓝 z] g) :
    localEuclideanLaplacian f z = localEuclideanLaplacian g z := by
  rw [chartClassical_laplacian_eq_mathlib, chartClassical_laplacian_eq_mathlib]
  exact (InnerProductSpace.laplacian_congr_nhds h).self_of_nhds

theorem chartClassical_laplacian_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    localEuclideanLaplacian (fun w => f w + g w) z =
      localEuclideanLaplacian f z + localEuclideanLaplacian g z := by
  simp only [chartClassical_laplacian_eq_mathlib]
  exact hf.laplacian_add hg

theorem chartClassical_laplacian_neg {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    localEuclideanLaplacian (fun w => -f w) z = -localEuclideanLaplacian f z := by
  simp only [chartClassical_laplacian_eq_mathlib]
  simpa only [neg_one_smul] using InnerProductSpace.laplacian_smul (-1 : ℂ) hf

theorem chartClassical_laplacian_const (c z : ℂ) :
    localEuclideanLaplacian (fun _ : ℂ => c) z = 0 := by
  simp [localEuclideanLaplacian]

theorem chartClassical_laplacian_sub_const {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (c : ℂ) :
    localEuclideanLaplacian (fun w => f w - c) z = localEuclideanLaplacian f z := by
  simpa only [sub_eq_add_neg, chartClassical_laplacian_const, add_zero] using
    chartClassical_laplacian_add hf
      (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℂ => -c) z)

/-- The actual translated real logarithm is harmonic away from its pole. -/
theorem chartLogNormAt_classical_laplacian (a : ℂ) {z : ℂ} (hz : z ≠ a) :
    localEuclideanLaplacian (chartLogNormAt a) z = 0 := by
  have han : AnalyticAt ℂ (fun w : ℂ => w - a) z :=
    (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) z).sub analyticAt_const
  have hh : HarmonicAt (chartLogNormAt a) z := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, chartLogNormAt, chartLogNorm]
      using (han.harmonicAt_log_norm (sub_ne_zero.mpr hz)).comp_CLM Complex.ofRealCLM
  rw [chartClassical_laplacian_eq_mathlib]
  exact hh.2.self_of_nhds

/-- Translation leaves the two real derivative coefficients unchanged. -/
theorem chartLogNormAt_fderiv_one (a : ℂ) {z : ℂ} (hz : z ≠ a) :
    fderiv ℝ (chartLogNormAt a) z 1 = (((z - a)⁻¹).re : ℂ) := by
  change fderiv ℝ (fun w : ℂ => chartLogNorm (w + -a)) z 1 = _
  rw [fderiv_comp_add_right]
  exact chartLogNorm_fderiv_one (sub_ne_zero.mpr hz)

theorem chartLogNormAt_fderiv_I (a : ℂ) {z : ℂ} (hz : z ≠ a) :
    fderiv ℝ (chartLogNormAt a) z I = -(((z - a)⁻¹).im : ℂ) := by
  change fderiv ℝ (fun w : ℂ => chartLogNorm (w + -a)) z I = _
  rw [fderiv_comp_add_right]
  exact chartLogNorm_fderiv_I (sub_ne_zero.mpr hz)

/-- A genuine test realizes the smooth logarithm germ; no extension premise is supplied. -/
theorem exists_chartLogNormAt_test_germ (a z : ℂ) (hz : z ≠ a) :
    ∃ t : 𝓓((⊤ : Opens ℂ), ℂ), (t : ℂ → ℂ) =ᶠ[𝓝 z] chartLogNormAt a := by
  have hf : ContDiffOn ℝ ∞ (chartLogNormAt a) ({a}ᶜ : Set ℂ) :=
    fun w hw => (chartLogNormAt_contDiffAt a hw).contDiffWithinAt
  obtain ⟨r, hr, _, g, hg, hgc, _, he⟩ :=
    exists_smoothCompactSupport_tsupport_subset_eqOn_ball
      isClosed_singleton.isOpen_compl hz hf
  let t : 𝓓((⊤ : Opens ℂ), ℂ) := ⟨g, hg, hgc, fun _ _ => Set.mem_univ _⟩
  refine ⟨t, ?_⟩
  filter_upwards [ball_mem_nhds z hr] with w hw
  exact he hw

/-- The residual is literally the product Hessian trace at every non-pole point. -/
theorem chartLogResidual_classical_laplacian {Ω : Opens ℂ}
    (χ : 𝓓(Ω, ℂ)) (a : ℂ) {z : ℂ} (hz : z ≠ a) :
    localEuclideanLaplacian (fun w => χ w * chartLogNormAt a w) z =
      chartLogResidual χ a z := by
  obtain ⟨t, ht⟩ := exists_chartLogNormAt_test_germ a z hz
  have heq : (fun w => χ w * chartLogNormAt a w) =ᶠ[𝓝 z]
      (chartLogTestProduct χ t : ℂ → ℂ) := by
    filter_upwards [ht] with w hw
    exact congrArg (fun v : ℂ => χ w * v) hw.symm
  have hd := ht.fderiv_eq (𝕜 := ℝ)
  have hΔ : chartLaplacian (⊤ : Opens ℂ) t z = 0 := by
    rw [chartLog_chartLaplacian_eq_localEuclideanLaplacian,
      chartClassical_laplacian_congr ht, chartLogNormAt_classical_laplacian a hz]
  rw [chartClassical_laplacian_congr heq,
    ← chartLog_chartLaplacian_eq_localEuclideanLaplacian,
    chartLogTestProduct_laplacian]
  change chartLaplacian Ω χ z * t z + χ z * chartLaplacian (⊤ : Opens ℂ) t z +
    2 * (chartDirectional Ω 1 χ z * fderiv ℝ t z 1 +
      chartDirectional Ω I χ z * fderiv ℝ t z I) = _
  rw [ht.self_of_nhds, hΔ, hd, chartLogNormAt_fderiv_one a hz,
    chartLogNormAt_fderiv_I a hz]
  unfold chartLogResidual
  ring

/-- The sign for the positive logarithmic potential is fixed by its actual definition. -/
theorem chartCutoffNegLogPotential_classical_laplacian
    (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) {z : ℂ} (hz : z ≠ a) :
    localEuclideanLaplacian (chartCutoffNegLogPotential Ω a ha) z =
      -chartCutoffLogResidual Ω a ha z := by
  have hf : ContDiffAt ℝ 2
      (fun w => chartLogCutoff Ω a ha w * chartLogNormAt a w) z :=
    ((chartLogCutoff Ω a ha).contDiff.contDiffAt.mul
      (chartLogNormAt_contDiffAt a hz)).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  change localEuclideanLaplacian
    (fun w => -(chartLogCutoff Ω a ha w * chartLogNormAt a w)) z = _
  rw [chartClassical_laplacian_neg hf, chartLogResidual_classical_laplacian _ a hz]
  rfl

end ArithCoh.Archimedean
