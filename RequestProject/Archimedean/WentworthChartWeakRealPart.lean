module

public import RequestProject.Archimedean.ChartDbarClosedDirectional
public import RequestProject.Archimedean.WentworthPlaneChartTest
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false

/-! The original closed complex-chart graph supplies actual real weak
Cartesian derivatives on the real plane. Their local integrability and test
identities are derived, with the exact complex-to-plane volume normalization. -/
@[expose] public noncomputable section
open TopologicalSpace MeasureTheory
open scoped Distributions ContDiff
namespace ArithCoh.Archimedean.WentworthCollar

/-- Literal real part of the original chart representative in plane coordinates. -/
def chartPlaneReal (u : ChartL2) (p : Plane) : ℝ :=
  (u (Complex.measurableEquivRealProd.symm p)).re

theorem chartPlaneReal_memLp (u : ChartL2) :
    MemLp (chartPlaneReal u) 2 (volume : Measure Plane) := by
  exact (Complex.reCLM.comp_memLp u).comp_measurePreserving
    Complex.volume_preserving_equiv_real_prod.symm

theorem chartPlaneReal_locallyIntegrable (u : ChartL2) :
    LocallyIntegrable (chartPlaneReal u) (volume : Measure Plane) :=
  (chartPlaneReal_memLp u).locallyIntegrable (by norm_num)

/-- Exact real pairing of an original chart test, with no Jacobian factor. -/
theorem chartTestL2_inner_re_plane (u : ChartL2)
    (t : 𝓓((⊤ : Opens ℂ), ℂ)) (ψ : Plane → ℝ)
    (ht : ∀ z, t z = (ψ (Complex.measurableEquivRealProd z) : ℂ)) :
    (inner ℂ u (chartTestL2 t)).re = ∫ p, chartPlaneReal u p * ψ p := by
  calc
    (inner ℂ u (chartTestL2 t)).re =
        ∫ z : ℂ, (u z).re * ψ (Complex.measurableEquivRealProd z) := by
      rw [L2.inner_def]
      calc
        (∫ z : ℂ, inner ℂ (u z) (chartTestL2 t z)).re =
            ∫ z : ℂ, (inner ℂ (u z) (chartTestL2 t z)).re :=
          (Complex.reCLM.integral_comp_comm
            (L2.integrable_inner (𝕜 := ℂ) u (chartTestL2 t))).symm
        _ = ∫ z : ℂ, (u z).re * ψ (Complex.measurableEquivRealProd z) := by
          apply integral_congr_ae
          filter_upwards [coeFn_chartTestL2 t] with z hz
          simp [hz, ht z, Complex.mul_re, mul_comm]
    _ = ∫ p, chartPlaneReal u p * ψ p := by
      simpa only [chartPlaneReal, MeasurableEquiv.symm_apply_apply] using
        Complex.volume_preserving_equiv_real_prod.integral_comp'
          (fun p => chartPlaneReal u p * ψ p)

/-- Every element of the actual closed dbar graph has real plane weak
partials. No weak-derivative field or Sobolev regularity premise is supplied. -/
theorem chartDbarClosedGraph_exists_real_plane_weak_partials
    {p : ChartL2 × ChartL2} (hp : p ∈ chartDbarClosedGraph) :
    ∃ X Y : Plane → ℝ,
      MemLp X 2 (volume : Measure Plane) ∧ MemLp Y 2 (volume : Measure Plane) ∧
      (∀ (φ : Plane → ℝ), HasCompactSupport φ → ContDiff ℝ ∞ φ →
        (∫ q, X q * φ q) = -(∫ q, chartPlaneReal p.1 q * dx φ q)) ∧
      (∀ (φ : Plane → ℝ), HasCompactSupport φ → ContDiff ℝ ∞ φ →
        (∫ q, Y q * φ q) = -(∫ q, chartPlaneReal p.1 q * dy φ q)) := by
  obtain ⟨gx, gy, hx, hy, _⟩ := chartDbarClosedGraph_exists_weak_directionals hp
  refine ⟨chartPlaneReal gx, chartPlaneReal gy,
    chartPlaneReal_memLp gx, chartPlaneReal_memLp gy, ?_, ?_⟩
  · intro φ hC hφ
    calc
      (∫ q, chartPlaneReal gx q * φ q) =
          (inner ℂ gx (chartTestL2 (planeChartTest hC hφ))).re :=
        (chartTestL2_inner_re_plane gx (planeChartTest hC hφ) φ (fun _ => rfl)).symm
      _ = -(inner ℂ p.1
          (chartTestL2 (chartDirectional ⊤ 1 (planeChartTest hC hφ)))).re := by
        simpa only [Complex.neg_re] using congrArg Complex.re (hx (planeChartTest hC hφ))
      _ = -(∫ q, chartPlaneReal p.1 q * dx φ q) :=
        congrArg Neg.neg (chartTestL2_inner_re_plane p.1
          (chartDirectional ⊤ 1 (planeChartTest hC hφ)) (dx φ)
          (planeChartTest_directional_one hC hφ))
  · intro φ hC hφ
    calc
      (∫ q, chartPlaneReal gy q * φ q) =
          (inner ℂ gy (chartTestL2 (planeChartTest hC hφ))).re :=
        (chartTestL2_inner_re_plane gy (planeChartTest hC hφ) φ (fun _ => rfl)).symm
      _ = -(inner ℂ p.1
          (chartTestL2 (chartDirectional ⊤ Complex.I (planeChartTest hC hφ)))).re := by
        simpa only [Complex.neg_re] using congrArg Complex.re (hy (planeChartTest hC hφ))
      _ = -(∫ q, chartPlaneReal p.1 q * dy φ q) :=
        congrArg Neg.neg (chartTestL2_inner_re_plane p.1
          (chartDirectional ⊤ Complex.I (planeChartTest hC hφ)) (dy φ)
          (planeChartTest_directional_I hC hφ))

end ArithCoh.Archimedean.WentworthCollar
end
