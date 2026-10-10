module

public import RequestProject.Archimedean.ChartWeightedDbarAdjointTest
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! New actual AH-weighted compact-test L2 functional, 2026-10-10.
This class is built from its literal original compact coefficient. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

/-- The actual plane class of the original AH-weighted compact test. -/
def chartAreaLineTestL2 (A H : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (v : 𝓓(Ω, ℂ)) : Lp ℂ 2 (volume : Measure ℂ) :=
  let w := chartSmoothMultiplierTest (fun x => ((A x * H x : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hA.mul hH)) v
  (w.contDiff.continuous.memLp_of_hasCompactSupport w.hasCompactSupport).toLp w

theorem chartAreaLineTestL2_ae_eq (A H : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω) (v : 𝓓(Ω, ℂ)) :
    (chartAreaLineTestL2 A H hA hH v : ℂ → ℂ) =ᵐ[volume]
      fun x => ((A x * H x : ℝ) : ℂ) * v x := by
  let w := chartSmoothMultiplierTest (fun x => ((A x * H x : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hA.mul hH)) v
  have hw : MemLp w 2 (volume : Measure ℂ) :=
    w.contDiff.continuous.memLp_of_hasCompactSupport w.hasCompactSupport
  exact hw.coeFn_toLp

theorem chartAreaLineTestL2_inner (A H : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω) (v : 𝓓(Ω, ℂ))
    (u : Lp ℂ 2 (volume : Measure ℂ)) :
    inner ℂ (chartAreaLineTestL2 A H hA hH v) u =
      ∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) * u x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [chartAreaLineTestL2_ae_eq A H hA hH v] with x hx
  rw [hx, RCLike.inner_apply']
  simp only [map_mul, Complex.conj_ofReal, Complex.star_def]

end ArithCoh.Archimedean
