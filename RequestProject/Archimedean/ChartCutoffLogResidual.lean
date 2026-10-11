module

public import RequestProject.Archimedean.ChartLogNormTranslation
public import RequestProject.Archimedean.ChartLogNormLaplacianCharge
public import RequestProject.Archimedean.ChartCompactTargetCutoff
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# The actual smooth cutoff logarithmic residual

A real compact chart cutoff is constructed from the singleton pole and then
complexified. The residual is the literal product-rule expression for the
cutoff logarithm. It is identically zero near the pole because the cutoff is
one there, smooth everywhere, and compactly supported in the original chart.
No smooth residual, weak equation, or regular part is supplied as input.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

/-- The existing test-space Laplacian is the literal real Hessian trace. -/
theorem chartLog_chartLaplacian_eq_localEuclideanLaplacian {Ω : Opens ℂ}
    (χ : 𝓓(Ω, ℂ)) (z : ℂ) :
    chartLaplacian Ω χ z = localEuclideanLaplacian χ z := by
  have hχ : ContDiff ℝ 2 (χ : ℂ → ℂ) := χ.contDiff.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  rw [localEuclideanLaplacian_eq_directional hχ.contDiffAt]
  rfl

/-- The literal residual formula, with no inferred differentiability at its pole. -/
def chartLogResidual {Ω : Opens ℂ} (χ : 𝓓(Ω, ℂ)) (a z : ℂ) : ℂ :=
  chartLaplacian Ω χ z * chartLogNormAt a z +
    2 * (chartDirectional Ω 1 χ z * (((z - a)⁻¹).re : ℂ) -
      chartDirectional Ω I χ z * (((z - a)⁻¹).im : ℂ))

/-- A genuinely constant cutoff germ has zero residual, including at the pole. -/
theorem chartLogResidual_eq_zero_of_eventuallyEq_const {Ω : Opens ℂ}
    (χ : 𝓓(Ω, ℂ)) (a z c : ℂ)
    (hχ : (χ : ℂ → ℂ) =ᶠ[𝓝 z] fun _ => c) :
    chartLogResidual χ a z = 0 := by
  have hd : fderiv ℝ (χ : ℂ → ℂ) =ᶠ[𝓝 z] fun _ => 0 := by
    simpa only [fderiv_fun_const] using hχ.fderiv (𝕜 := ℝ)
  have hdx : fderiv ℝ (χ : ℂ → ℂ) z = 0 := hd.self_of_nhds
  have hdd : fderiv ℝ (fderiv ℝ (χ : ℂ → ℂ)) z = 0 := by
    simpa only [fderiv_const_apply] using hd.fderiv_eq (𝕜 := ℝ)
  simp only [chartLogResidual, chartLog_chartLaplacian_eq_localEuclideanLaplacian,
    localEuclideanLaplacian, hdd, ContinuousLinearMap.zero_apply,
    chartDirectional_apply, hdx, zero_mul, sub_self, mul_zero, add_zero]

/-- The literal residual is zero on a neighborhood of every constant cutoff germ. -/
theorem chartLogResidual_eventuallyEq_zero_of_eventuallyEq_const {Ω : Opens ℂ}
    (χ : 𝓓(Ω, ℂ)) (a z c : ℂ)
    (hχ : (χ : ℂ → ℂ) =ᶠ[𝓝 z] fun _ => c) :
    chartLogResidual χ a =ᶠ[𝓝 z] 0 := by
  filter_upwards [hχ.eventuallyEq_nhds] with w hw
  exact chartLogResidual_eq_zero_of_eventuallyEq_const χ a w c hw

/-- Support control is proved for the actual residual expression. -/
theorem chartLogResidual_tsupport_subset {Ω : Opens ℂ} (χ : 𝓓(Ω, ℂ)) (a : ℂ) :
    tsupport (chartLogResidual χ a) ⊆ tsupport χ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  have hχ : (χ : ℂ → ℂ) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
  exact (Function.mem_support.mp hz)
    (chartLogResidual_eq_zero_of_eventuallyEq_const χ a z 0 hχ)

theorem chartLogResidual_hasCompactSupport {Ω : Opens ℂ} (χ : 𝓓(Ω, ℂ)) (a : ℂ) :
    HasCompactSupport (chartLogResidual χ a) :=
  χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    (chartLogResidual_tsupport_subset χ a)

/-- All non-pole points use actual smooth logarithms and actual rational coefficients. -/
theorem chartLogResidual_contDiffAt_of_ne {Ω : Opens ℂ} (χ : 𝓓(Ω, ℂ))
    (a : ℂ) {z : ℂ} (hz : z ≠ a) :
    ContDiffAt ℝ ∞ (chartLogResidual χ a) z := by
  have hs : ContDiffAt ℝ ∞ (fun w : ℂ => w - a) z :=
    (contDiffAt_id : ContDiffAt ℝ ∞ (id : ℂ → ℂ) z).sub
      (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℂ => a) z)
  have hi : ContDiffAt ℝ ∞ (fun w : ℂ => (w - a)⁻¹) z :=
    hs.inv (sub_ne_zero.mpr hz)
  have hr : ContDiffAt ℝ ∞ (fun w : ℂ => (((w - a)⁻¹).re : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (Complex.reCLM.contDiff.contDiffAt.comp z hi)
  have him : ContDiffAt ℝ ∞ (fun w : ℂ => (((w - a)⁻¹).im : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (Complex.imCLM.contDiff.contDiffAt.comp z hi)
  exact ((chartLaplacian Ω χ).contDiff.contDiffAt.mul
      (chartLogNormAt_contDiffAt a hz)).add
    ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℂ => (2 : ℂ)) z).mul
      (((chartDirectional Ω 1 χ).contDiff.contDiffAt.mul hr).sub
        ((chartDirectional Ω I χ).contDiff.contDiffAt.mul him)))

/-- A smooth cutoff with a constant germ at the pole gives an actually smooth residual. -/
theorem chartLogResidual_contDiff_of_eventuallyEq_const {Ω : Opens ℂ}
    (χ : 𝓓(Ω, ℂ)) (a c : ℂ)
    (hχ : (χ : ℂ → ℂ) =ᶠ[𝓝 a] fun _ => c) :
    ContDiff ℝ ∞ (chartLogResidual χ a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = a
  · subst z
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℂ => (0 : ℂ)) a).congr_of_eventuallyEq
        (chartLogResidual_eventuallyEq_zero_of_eventuallyEq_const χ a a c hχ)
  · exact chartLogResidual_contDiffAt_of_ne χ a hz

/-- A genuine compact cutoff inside the specified original chart, equal to one near a. -/
def chartLogCutoff (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) : 𝓓(Ω, ℂ) :=
  TestFunction.postcompCLM Complex.ofRealCLM
    (chartCompactTargetCutoff Ω {a} isCompact_singleton (singleton_subset_iff.mpr ha))

theorem chartLogCutoff_eventuallyEq_one (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) :
    (chartLogCutoff Ω a ha : ℂ → ℂ) =ᶠ[𝓝 a] 1 := by
  have h : ∀ᶠ z in 𝓝 a,
      chartCompactTargetCutoff Ω {a} isCompact_singleton
        (singleton_subset_iff.mpr ha) z = 1 := by
    simpa only [nhdsSet_singleton] using
      chartCompactTargetCutoff_eq_one_nhds Ω {a} isCompact_singleton
        (singleton_subset_iff.mpr ha)
  filter_upwards [h] with z hz
  change (chartCompactTargetCutoff Ω {a} isCompact_singleton
    (singleton_subset_iff.mpr ha) z : ℂ) = 1
  rw [hz, Complex.ofReal_one]

/-- The constructed smooth residual attached to the actual chart cutoff. -/
def chartCutoffLogResidual (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) : ℂ → ℂ :=
  chartLogResidual (chartLogCutoff Ω a ha) a

theorem chartCutoffLogResidual_contDiff (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) :
    ContDiff ℝ ∞ (chartCutoffLogResidual Ω a ha) :=
  chartLogResidual_contDiff_of_eventuallyEq_const (chartLogCutoff Ω a ha) a 1
    (chartLogCutoff_eventuallyEq_one Ω a ha)

theorem chartCutoffLogResidual_hasCompactSupport (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) :
    HasCompactSupport (chartCutoffLogResidual Ω a ha) :=
  chartLogResidual_hasCompactSupport (chartLogCutoff Ω a ha) a

theorem chartCutoffLogResidual_tsupport_subset (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) :
    tsupport (chartCutoffLogResidual Ω a ha) ⊆ Ω :=
  (chartLogResidual_tsupport_subset (chartLogCutoff Ω a ha) a).trans
    (chartLogCutoff Ω a ha).tsupport_subset

theorem chartCutoffLogResidual_notMem_tsupport_pole (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) :
    a ∉ tsupport (chartCutoffLogResidual Ω a ha) :=
  notMem_tsupport_iff_eventuallyEq.mpr
    (chartLogResidual_eventuallyEq_zero_of_eventuallyEq_const
      (chartLogCutoff Ω a ha) a a 1 (chartLogCutoff_eventuallyEq_one Ω a ha))

/-- The compact logarithmic potential for the positive flat normalization. -/
def chartCutoffNegLogPotential (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) (z : ℂ) : ℂ :=
  -(chartLogCutoff Ω a ha z * chartLogNormAt a z)

theorem chartCutoffNegLogPotential_integrable (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) :
    Integrable (chartCutoffNegLogPotential Ω a ha) volume :=
  ((chartLogNormAt_locallyIntegrable a).integrable_smul_left_of_hasCompactSupport
    (chartLogCutoff Ω a ha).contDiff.continuous
    (chartLogCutoff Ω a ha).hasCompactSupport).neg

theorem chartCutoffNegLogPotential_hasCompactSupport (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) :
    HasCompactSupport (chartCutoffNegLogPotential Ω a ha) :=
  (chartLogCutoff Ω a ha).hasCompactSupport.mul_right.neg

end ArithCoh.Archimedean
