module

public import RequestProject.Archimedean.ChartMetricEnergy
public import RequestProject.Archimedean.ChartDbarClosure
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Genuine test functions from smooth coefficients on an open chart -/

@[expose] public noncomputable section

open TopologicalSpace Filter MeasureTheory
open scoped Distributions ContDiff Topology

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

/-- The original continuous test function is determined by its actual L2 class. -/
theorem chartTestL2_injective : Function.Injective (chartTestL2 (Ω := Ω)) := by
  intro f g h
  have hae : (f : ℂ → ℂ) =ᵐ[volume] g := (coeFn_chartTestL2 f).symm.trans (by
    rw [h]
    exact coeFn_chartTestL2 g)
  exact TestFunction.ext (congrFun (Measure.eq_of_ae_eq hae
    f.contDiff.continuous g.contDiff.continuous))

def chartCoefficientTestOnPlane (f : 𝓓(Ω, ℂ)) : 𝓓((⊤ : Opens ℂ), ℂ) where
  toFun := f
  contDiff' := f.contDiff
  hasCompactSupport' := f.hasCompactSupport
  tsupport_subset' := Set.subset_univ _

theorem chartCoefficientTestOnPlane_l2 (f : 𝓓(Ω, ℂ)) :
    chartTestL2 (chartCoefficientTestOnPlane f) = chartTestL2 f := by
  apply Lp.ext
  exact (coeFn_chartTestL2 (chartCoefficientTestOnPlane f)).trans (coeFn_chartTestL2 f).symm

theorem chartCoefficientTestOnPlane_dbar (f : 𝓓(Ω, ℂ)) :
    chartDbar ⊤ (chartCoefficientTestOnPlane f) =
      chartCoefficientTestOnPlane (chartDbar Ω f) := TestFunction.ext (fun _ => rfl)

theorem chartCoefficientTest_closedGraph_mem (f : 𝓓(Ω, ℂ)) :
    (chartTestL2 f, chartTestL2 (chartDbar Ω f)) ∈ chartDbarClosedGraph := by
  have h := chartDbarTestGraph_mem (chartCoefficientTestOnPlane f)
  rw [chartCoefficientTestOnPlane_dbar, chartCoefficientTestOnPlane_l2,
    chartCoefficientTestOnPlane_l2] at h
  exact h

/-- Multiplication by a supported smooth scalar only needs smoothness of the
coefficient on the original open set, including at its closed scalar support. -/
theorem chartSupportedCoefficient_contDiff {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ Ω)
    {F : ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F Ω) :
    ContDiff ℝ ∞ (fun z => ψ z • F z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport ψ
  · exact hψ.contDiffAt.smul (hF.contDiffAt (Ω.isOpen.mem_nhds (hs hz)))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    exact (notMem_tsupport_iff_eventuallyEq.mp hz).mono (fun y hy => by
      change ψ y = 0 at hy
      simp only [hy, zero_smul])

def chartSupportedCoefficientTest (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω)
    (F : ℂ → ℂ) (hF : ContDiffOn ℝ ∞ F Ω) : 𝓓(Ω, ℂ) where
  toFun z := ψ z • F z
  contDiff' := chartSupportedCoefficient_contDiff hψ hs hF
  hasCompactSupport' := hc.smul_right
  tsupport_subset' := (tsupport_smul_subset_left ψ F).trans hs

theorem chartSupportedCoefficientTest_tsupport (ψ : ℂ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω)
    (F : ℂ → ℂ) (hF : ContDiffOn ℝ ∞ F Ω) :
    tsupport (chartSupportedCoefficientTest ψ hψ hc hs F hF) ⊆ tsupport ψ :=
  tsupport_smul_subset_left ψ F

end ArithCoh.Archimedean
