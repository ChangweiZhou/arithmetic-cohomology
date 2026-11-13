module

public import RequestProject.Archimedean.ChartSimpleParameterFactor
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Literal Green coefficients after division by an actual simple parameter.
These are functions, not abstract metric records. The geometric producer in
ComplexFibreCartierGreenWeight supplies the analytic unit and Green identity. -/

@[expose] public noncomputable section
open Filter
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

/-- The regularized norm coefficient for a regular part and a holomorphic unit. -/
def chartCartierGreenNormCoefficient (r u : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.exp (-(r z).re) / ‖u z‖

/-- The corresponding literal squared metric coefficient. -/
def chartCartierGreenWeight (r u : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.exp (-(2 * (r z).re)) / Complex.normSq (u z)

theorem chartCartierGreenNormCoefficient_sq (r u : ℂ → ℂ) (z : ℂ) :
    chartCartierGreenNormCoefficient r u z ^ 2 = chartCartierGreenWeight r u z := by
  have he : Real.exp (-(r z).re) ^ 2 = Real.exp (-(2 * (r z).re)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [chartCartierGreenNormCoefficient, chartCartierGreenWeight,
    div_pow, he, Complex.normSq_eq_norm_sq]

theorem chartCartierGreenNormCoefficient_pos {r u : ℂ → ℂ} {z : ℂ}
    (hu : u z ≠ 0) : 0 < chartCartierGreenNormCoefficient r u z :=
  div_pos (Real.exp_pos _) (norm_pos_iff.mpr hu)

theorem chartCartierGreenWeight_pos {r u : ℂ → ℂ} {z : ℂ}
    (hu : u z ≠ 0) : 0 < chartCartierGreenWeight r u z :=
  div_pos (Real.exp_pos _) (Complex.normSq_pos.mpr hu)

/-- Smoothness is obtained from the real regular part and the produced unit. -/
theorem chartCartierGreenNormCoefficient_contDiffAt {r u : ℂ → ℂ} {z : ℂ}
    (hr : ContDiffAt ℝ ∞ r z) (hu : AnalyticAt ℂ u z) (hne : u z ≠ 0) :
    ContDiffAt ℝ ∞ (chartCartierGreenNormCoefficient r u) z := by
  have hR : ContDiffAt ℝ ∞ (fun w => (r w).re) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z hr
  have hU : ContDiffAt ℝ ∞ u z := hu.contDiffAt.restrict_scalars ℝ
  exact (Real.contDiff_exp.contDiffAt.comp z hR.neg).div
    (hU.norm ℂ hne) (norm_ne_zero_iff.mpr hne)

theorem chartCartierGreenWeight_contDiffAt {r u : ℂ → ℂ} {z : ℂ}
    (hr : ContDiffAt ℝ ∞ r z) (hu : AnalyticAt ℂ u z) (hne : u z ≠ 0) :
    ContDiffAt ℝ ∞ (chartCartierGreenWeight r u) z := by
  have hs := (chartCartierGreenNormCoefficient_contDiffAt hr hu hne).pow 2
  simpa only [chartCartierGreenNormCoefficient_sq] using hs

/-- The local section equation is valid even at the pole. -/
theorem chartCartierGreen_section_eventuallyEq
    {g : ℂ → ℝ} {r f u : ℂ → ℂ} {a : ℂ}
    (hg : g =ᶠ[𝓝 a] fun z => ‖z - a‖ * Real.exp (-(r z).re))
    (hf : ∀ z, f z = (z - a) * u z)
    (hu : ∀ᶠ z in 𝓝 a, u z ≠ 0) :
    g =ᶠ[𝓝 a] fun z => ‖f z‖ * chartCartierGreenNormCoefficient r u z := by
  filter_upwards [hg, hu] with z hgz huz
  rw [hgz, hf z, norm_mul, chartCartierGreenNormCoefficient]
  have hn : ‖u z‖ ≠ 0 := norm_ne_zero_iff.mpr huz
  field_simp [hn] <;> ring

/-- The actual quotient agrees with the explicit regular coefficient off the pole. -/
theorem chartCartierGreen_ratio_eventuallyEq
    {g : ℂ → ℝ} {r f u : ℂ → ℂ} {a : ℂ}
    (hg : g =ᶠ[𝓝 a] fun z => ‖z - a‖ * Real.exp (-(r z).re))
    (hf : ∀ z, f z = (z - a) * u z) :
    (fun z => g z / ‖f z‖) =ᶠ[𝓝[≠] a]
      chartCartierGreenNormCoefficient r u := by
  filter_upwards [hg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with z hgz hza
  change z ≠ a at hza
  rw [hgz, hf z, norm_mul, chartCartierGreenNormCoefficient]
  exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza))

theorem chartCartierGreen_square_ratio_eventuallyEq
    {g : ℂ → ℝ} {r f u : ℂ → ℂ} {a : ℂ}
    (hg : g =ᶠ[𝓝 a] fun z => ‖z - a‖ * Real.exp (-(r z).re))
    (hf : ∀ z, f z = (z - a) * u z) :
    (fun z => g z ^ 2 / Complex.normSq (f z)) =ᶠ[𝓝[≠] a]
      chartCartierGreenWeight r u := by
  filter_upwards [chartCartierGreen_ratio_eventuallyEq hg hf] with z hz
  rw [Complex.normSq_eq_norm_sq, ← div_pow, hz, chartCartierGreenNormCoefficient_sq]

/-- Both actual quotients have the literal positive regularized limits. -/
theorem chartCartierGreen_ratio_limit
    {g : ℂ → ℝ} {r f u : ℂ → ℂ} {a : ℂ}
    (hg : g =ᶠ[𝓝 a] fun z => ‖z - a‖ * Real.exp (-(r z).re))
    (hf : ∀ z, f z = (z - a) * u z)
    (hr : ContDiffAt ℝ ∞ r a) (hu : AnalyticAt ℂ u a) (hne : u a ≠ 0) :
    Tendsto (fun z => g z / ‖f z‖) (𝓝[≠] a)
      (𝓝 (chartCartierGreenNormCoefficient r u a)) := by
  exact Filter.Tendsto.congr' (chartCartierGreen_ratio_eventuallyEq hg hf).symm
    ((chartCartierGreenNormCoefficient_contDiffAt hr hu hne).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)

theorem chartCartierGreen_square_ratio_limit
    {g : ℂ → ℝ} {r f u : ℂ → ℂ} {a : ℂ}
    (hg : g =ᶠ[𝓝 a] fun z => ‖z - a‖ * Real.exp (-(r z).re))
    (hf : ∀ z, f z = (z - a) * u z)
    (hr : ContDiffAt ℝ ∞ r a) (hu : AnalyticAt ℂ u a) (hne : u a ≠ 0) :
    Tendsto (fun z => g z ^ 2 / Complex.normSq (f z)) (𝓝[≠] a)
      (𝓝 (chartCartierGreenWeight r u a)) := by
  exact Filter.Tendsto.congr' (chartCartierGreen_square_ratio_eventuallyEq hg hf).symm
    ((chartCartierGreenWeight_contDiffAt hr hu hne).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)

end ArithCoh.Archimedean
