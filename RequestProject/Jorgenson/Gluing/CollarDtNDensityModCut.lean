module

public import RequestProject.Jorgenson.Gluing.CollarDtNDensityOutside

/-!
# Radial cutoffs and cut-off sections in the neck chart (gluing route, B6, `hMod`)

* `exists_radial_cutoff`: for `0 < a < b₁ ≤ b₂ < c` a smooth compactly supported
  `ζ : ℂ → ℝ`, `ζ(z) = φ(|z|²)` with `φ` a bump, with `tsupport ζ ⊆ {a < |z| < c}` and
  `ζ = 1` near every `z` with `b₁ ≤ |z| ≤ b₂`;
* `cutSec 𝔛 f j ζ`: the global section of the chart test `ζ · F_f` (`complexFibreLocalizedChartTest`);
  its coefficient in chart `j` is `ζ · F_f` (`coeff_cutSec_self`), its ∂̄-coefficient is that of
  `f` where `ζ = 1` near the point (`dbarCoeff_cutSec_self`), and it is supported in the
  pull-backs of any region containing `tsupport ζ` (`cutSec_supp`);
* linearity of the original coefficients (`coeff_sub'`, `dbarCoeff_add'`, `dbarCoeff_sub'`);
* `traceSmooth_eq_of_coeff`: the trace on a neck circle depends only on the coefficient on the
  circle (and on `r₀`, `τ`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Distributions
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-- **A smooth radial cutoff**: `= 1` near `b₁ ≤ |z| ≤ b₂`, supported in `a < |z| < c`. -/
theorem exists_radial_cutoff {a b₁ b₂ c : ℝ} (ha : 0 < a) (hab : a < b₁) (hb : b₁ ≤ b₂)
    (hbc : b₂ < c) :
    ∃ ζ : ℂ → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ openAnnRegion a c ∧
      ∀ z : ℂ, b₁ ≤ ‖z‖ → ‖z‖ ≤ b₂ → ζ =ᶠ[𝓝 z] fun _ => 1 := by
  set m := (b₁ ^ 2 + b₂ ^ 2) / 2
  set w := (b₂ ^ 2 - b₁ ^ 2) / 2
  set d := min (b₁ ^ 2 - a ^ 2) (c ^ 2 - b₂ ^ 2) / 3
  have hb2 : b₁ ^ 2 ≤ b₂ ^ 2 := by gcongr; linarith
  have hw : 0 ≤ w := by simp only [w]; linarith
  have hd1 : 0 < b₁ ^ 2 - a ^ 2 := by nlinarith
  have hd2 : 0 < c ^ 2 - b₂ ^ 2 := by nlinarith
  have hd : 0 < d := by simp only [d]; positivity
  have hdA : 3 * d ≤ b₁ ^ 2 - a ^ 2 := by
    simp only [d]; linarith [min_le_left (b₁ ^ 2 - a ^ 2) (c ^ 2 - b₂ ^ 2)]
  have hdC : 3 * d ≤ c ^ 2 - b₂ ^ 2 := by
    simp only [d]; linarith [min_le_right (b₁ ^ 2 - a ^ 2) (c ^ 2 - b₂ ^ 2)]
  let φ : ContDiffBump m := ⟨w + d, w + 2 * d, by linarith, by linarith⟩
  have hrO : φ.rOut = w + 2 * d := rfl
  have hg : Continuous fun z : ℂ => ‖z‖ ^ 2 := continuous_norm.pow 2
  have hzero : ∀ z : ℂ, (‖z‖ ≤ a ∨ c ≤ ‖z‖) → φ (‖z‖ ^ 2) = 0 := by
    intro z hz
    refine Function.notMem_support.mp fun h => ?_
    rw [φ.support_eq, mem_ball, Real.dist_eq, abs_lt, hrO] at h
    have hn := norm_nonneg z
    rcases hz with hz | hz
    · have : ‖z‖ ^ 2 ≤ a ^ 2 := by gcongr
      simp only [m, w] at h; linarith [h.1]
    · have : c ^ 2 ≤ ‖z‖ ^ 2 := by gcongr; linarith
      simp only [m, w] at h; linarith [h.2]
  refine ⟨fun z => φ (‖z‖ ^ 2), φ.contDiff.comp (contDiff_norm_sq ℝ), ?_, ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) c) fun z hz => ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    exact hzero z (Or.inr hz.le)
  · have hcl : IsClosed {z : ℂ | dist (‖z‖ ^ 2) m ≤ w + 2 * d} :=
      isClosed_le (hg.dist continuous_const) continuous_const
    refine (closure_minimal (fun z hz => ?_) hcl).trans fun z hz => ?_
    · have h' : ‖z‖ ^ 2 ∈ Function.support φ := hz
      rw [φ.support_eq, mem_ball, hrO] at h'
      exact h'.le
    · have hz' : dist (‖z‖ ^ 2) m ≤ w + 2 * d := hz
      rw [Real.dist_eq, abs_le] at hz'
      have hn := norm_nonneg z
      refine ⟨?_, ?_⟩
      · change a < ‖z‖
        by_contra hc; push_neg at hc
        have : ‖z‖ ^ 2 ≤ a ^ 2 := by gcongr
        simp only [m, w] at hz'; linarith [hz'.1]
      · change ‖z‖ < c
        by_contra hc; push_neg at hc
        have : c ^ 2 ≤ ‖z‖ ^ 2 := by gcongr; linarith
        simp only [m, w] at hz'; linarith [hz'.2]
  · intro z h1 h2
    have hn := norm_nonneg z
    have hU : IsOpen {y : ℂ | dist (‖y‖ ^ 2) m < w + d} :=
      isOpen_lt (hg.dist continuous_const) continuous_const
    have hz : z ∈ {y : ℂ | dist (‖y‖ ^ 2) m < w + d} := by
      change dist (‖z‖ ^ 2) m < w + d
      have e1 : b₁ ^ 2 ≤ ‖z‖ ^ 2 := by gcongr; linarith
      have e2 : ‖z‖ ^ 2 ≤ b₂ ^ 2 := by gcongr
      rw [Real.dist_eq, abs_lt]; simp only [m, w]; constructor <;> linarith
    filter_upwards [hU.mem_nhds hz] with y hy
    exact φ.one_of_mem_closedBall (mem_closedBall.mpr (le_of_lt hy))

section Generic

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

theorem coeff_sub' (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) (z : ℂ) :
    complexFibreOriginalLineCoefficient 𝔛 (f - g) i z =
      complexFibreOriginalLineCoefficient 𝔛 f i z - complexFibreOriginalLineCoefficient 𝔛 g i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · simp only [complexFibreOriginalLineCoefficient, dif_pos hz]
    rfl
  · simp only [complexFibreOriginalLineCoefficient, dif_neg hz, sub_zero]

theorem dbarCoeff_add' (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) (z : ℂ) :
    complexFibreOriginalLineDbarCoefficient 𝔛 (f + g) i z =
      complexFibreOriginalLineDbarCoefficient 𝔛 f i z +
        complexFibreOriginalLineDbarCoefficient 𝔛 g i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · simp only [complexFibreOriginalLineDbarCoefficient, dif_pos hz, map_add]
    rfl
  · simp only [complexFibreOriginalLineDbarCoefficient, dif_neg hz, add_zero]

theorem dbarCoeff_sub' (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) (z : ℂ) :
    complexFibreOriginalLineDbarCoefficient 𝔛 (f - g) i z =
      complexFibreOriginalLineDbarCoefficient 𝔛 f i z -
        complexFibreOriginalLineDbarCoefficient 𝔛 g i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · simp only [complexFibreOriginalLineDbarCoefficient, dif_pos hz, map_sub]
    rfl
  · simp only [complexFibreOriginalLineDbarCoefficient, dif_neg hz, sub_zero]

/-- **The cut-off section**: the global section of the chart test `ζ · F_f`. -/
def cutSec (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : 𝔛.ι)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ)) : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ :=
  complexFibreGlobalChartTestSection 𝔛 j (complexFibreLocalizedChartTest 𝔛 f j ζ)

theorem coeff_cutSec_self (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : 𝔛.ι)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ)) (z : ℂ) :
    complexFibreOriginalLineCoefficient 𝔛 (cutSec 𝔛 f j ζ) j z =
      (ζ z : ℂ) * complexFibreOriginalLineCoefficient 𝔛 f j z := by
  rw [cutSec, complexFibreOriginalLineCoefficient_supportedChartTest_self]
  change ζ z • complexFibreOriginalLineCoefficient 𝔛 f j z = _
  rw [Complex.real_smul]

theorem dbarCoeff_cutSec_self (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : 𝔛.ι)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ)) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 j).target) (hζ : (ζ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1) :
    complexFibreOriginalLineDbarCoefficient 𝔛 (cutSec 𝔛 f j ζ) j z =
      complexFibreOriginalLineDbarCoefficient 𝔛 f j z := by
  rw [cutSec, complexFibreOriginalLineDbarCoefficient_globalChartTest_self]
  exact complexFibreLocalizedChartTest_dbar_eq 𝔛 f j ζ hz hζ

theorem cutSec_supp (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : 𝔛.ι)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ)) {R : Set ℂ} (hR : tsupport ζ ⊆ R) (i : 𝔛.ι)
    (z : ℂ) (hz : z ∉ regionPull 𝔛 j R i) :
    complexFibreOriginalLineCoefficient 𝔛 (cutSec 𝔛 f j ζ) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient 𝔛 (cutSec 𝔛 f j ζ) i z = 0 := by
  refine globalChartTest_supp 𝔛 j _ ?_ i z hz
  exact (tsupport_smul_subset_left (fun z => ζ z)
    (complexFibreOriginalLineCoefficient 𝔛 f j)).trans hR

/-- **The trace on a neck circle only depends on the coefficient on the circle.** -/
theorem traceSmooth_eq_of_coeff (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (c c' : NeckCircle 𝔛) (hr : c.r₀ = c'.r₀) (hτ : c.τ = c'.τ)
    (f g : ComplexFibreLineEnergySection 𝔛 P A H)
    (h : ∀ θ, complexFibreOriginalLineCoefficient 𝔛 (complexFibreLineEnergySectionEquiv 𝔛 P A H f)
        c.j (cyl (Real.log c.r₀) θ) =
      complexFibreOriginalLineCoefficient 𝔛 (complexFibreLineEnergySectionEquiv 𝔛 P A H g)
        c'.j (cyl (Real.log c.r₀) θ)) :
    traceSmooth c P A H f = traceSmooth c' P A H g := by
  ext n
  rw [traceSmooth_apply, traceSmooth_apply]
  unfold traceCoord NeckCircle.factor circleCoeff
  rw [← hr, ← hτ]
  congr 2
  funext θ
  exact h θ

end Generic

end ArithCoh.Jorgenson.Gluing.CollarDtN
