module

public import RequestProject.Archimedean.HeatKernelMassSupConvolution
public import Mathlib.MeasureTheory.Integral.Prod

/-! The genuine finite disjoint union of coordinate planes. Its measure is
counting measure on the chart index times the already used plane Lebesgue
measure. No measure on complex points of the curve is introduced. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

variable (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def finiteChartPlaneMeasure : Measure (I × ℂ) :=
  (Measure.count : Measure I).prod (volume : Measure ℂ)

instance : SFinite (finiteChartPlaneMeasure I) := by
  unfold finiteChartPlaneMeasure
  infer_instance

theorem integral_finiteChartPlaneMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : I × ℂ → E) (hf : Integrable f (finiteChartPlaneMeasure I)) :
    (∫ p, f p ∂finiteChartPlaneMeasure I) = ∑ i : I, ∫ z : ℂ, f (i, z) := by
  rw [finiteChartPlaneMeasure, integral_prod _ hf, integral_count]

abbrev FiniteChartArrayKernel := ℝ → I → I → ℂ → ℂ → ℂ

def finiteChartArrayAsKernel (K : FiniteChartArrayKernel I) :
    ℝ → (I × ℂ) → (I × ℂ) → ℂ := fun t x y => K t x.1 y.1 x.2 y.2

theorem measureHeatConvolution_finiteChartPlane (K L : FiniteChartArrayKernel I)
    (t : ℝ) (i k : I) (x y : ℂ)
    (hint : ∀ s ∈ Ioo 0 t, Integrable
      (fun p : I × ℂ => K (t - s) i p.1 x p.2 * L s p.1 k p.2 y)
      (finiteChartPlaneMeasure I)) :
    measureHeatConvolution (finiteChartPlaneMeasure I)
      (finiteChartArrayAsKernel I K) (finiteChartArrayAsKernel I L) t (i, x) (k, y) =
      ∫ s in Ioo 0 t, ∑ j : I, ∫ z : ℂ, K (t - s) i j x z * L s j k z y := by
  unfold measureHeatConvolution finiteChartArrayAsKernel
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  exact integral_finiteChartPlaneMeasure I _ (hint s hs)

end ArithCoh.Archimedean
