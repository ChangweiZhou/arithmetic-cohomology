module

public import RequestProject.Archimedean.ChartDbarEnergy
public import RequestProject.Archimedean.WentworthCollarDifferential

set_option autoImplicit false

/-! Actual compact plane tests, including the radial cutoff tests, define
original complex-chart test functions with their literal real partials. -/
@[expose] public noncomputable section
open TopologicalSpace
open scoped ContDiff Distributions
namespace ArithCoh.Archimedean.WentworthCollar

/-- The same real plane test in the original complex chart carrier. -/
def planeChartTest {φ : Plane → ℝ} (hC : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) : 𝓓((⊤ : Opens ℂ), ℂ) where
  toFun z := (φ (Complex.equivRealProdCLM z) : ℂ)
  contDiff' := Complex.ofRealCLM.contDiff.comp
    (hφ.comp Complex.equivRealProdCLM.contDiff)
  hasCompactSupport' :=
    (hC.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph).comp_left
      (map_zero Complex.ofRealCLM)
  tsupport_subset' := Set.subset_univ _

@[simp] theorem planeChartTest_apply {φ : Plane → ℝ}
    (hC : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ) (z : ℂ) :
    planeChartTest hC hφ z = (φ (z.re, z.im) : ℂ) := rfl

/-- The directional derivative of the actual chart test is obtained by
applying the actual real plane derivative to the same tangent vector. -/
theorem planeChartTest_directional {φ : Plane → ℝ}
    (hC : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ) (v z : ℂ) :
    chartDirectional ⊤ v (planeChartTest hC hφ) z =
      (fderiv ℝ φ (Complex.equivRealProdCLM z) (Complex.equivRealProdCLM v) : ℂ) := by
  have hd := Complex.ofRealCLM.hasFDerivAt.comp z
    (((hφ.differentiable (by simp)).differentiableAt
      (x := Complex.equivRealProdCLM z)).hasFDerivAt.comp z
        Complex.equivRealProdCLM.hasFDerivAt)
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hd.fderiv

/-- Exact Cartesian x-derivative, with no extra coordinate factor. -/
theorem planeChartTest_directional_one {φ : Plane → ℝ}
    (hC : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ) (z : ℂ) :
    chartDirectional ⊤ 1 (planeChartTest hC hφ) z = (dx φ (z.re, z.im) : ℂ) := by
  simpa only [Complex.equivRealProdCLM_apply, Complex.one_re, Complex.one_im, dx]
    using planeChartTest_directional hC hφ 1 z

/-- Exact Cartesian y-derivative, with no extra coordinate factor. -/
theorem planeChartTest_directional_I {φ : Plane → ℝ}
    (hC : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ) (z : ℂ) :
    chartDirectional ⊤ Complex.I (planeChartTest hC hφ) z =
      (dy φ (z.re, z.im) : ℂ) := by
  simpa only [Complex.equivRealProdCLM_apply, Complex.I_re, Complex.I_im, dy]
    using planeChartTest_directional hC hφ Complex.I z

end ArithCoh.Archimedean.WentworthCollar
end
