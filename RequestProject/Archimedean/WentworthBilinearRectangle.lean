module

public import RequestProject.Archimedean.WentworthBilinearDifferential
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

set_option autoImplicit false

/-! Actual bilinear Green formula on a rectangle with all boundary sides. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open MeasureTheory Set

/-- The bilinear first Green identity from the actual planar divergence theorem. -/
theorem rectangle_bilinear_green {u v : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (a b : Plane) (hab : a ≤ b) :
    (∫ p in Icc a b, mixedEnergy u v p + u p * laplace v p) =
      (((∫ x in a.1..b.1, mixedFluxY u v (x, b.2)) -
          ∫ x in a.1..b.1, mixedFluxY u v (x, a.2)) +
        ∫ θ in a.2..b.2, mixedFluxX u v (b.1, θ)) -
        ∫ θ in a.2..b.2, mixedFluxX u v (a.1, θ) := by
  have hx := contDiff_mixedFluxX hu hv
  have hy := contDiff_mixedFluxY hu hv
  have hc : Continuous (fun p : Plane =>
      (fderiv ℝ (mixedFluxX u v) p) (1, 0) +
        (fderiv ℝ (mixedFluxY u v) p) (0, 1)) :=
    (((hx.continuous_fderiv (by norm_num)).clm_apply continuous_const).add
      (((hy.continuous_fderiv (by norm_num)).clm_apply continuous_const)))
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (mixedFluxX u v) (mixedFluxY u v)
    (fderiv ℝ (mixedFluxX u v)) (fderiv ℝ (mixedFluxY u v)) a b hab
    hx.continuous.continuousOn hy.continuous.continuousOn
    (fun p _ => ((hx.differentiable (by norm_num)) p).hasFDerivAt)
    (fun p _ => ((hy.differentiable (by norm_num)) p).hasFDerivAt)
    hc.continuousOn.integrableOn_Icc
  have he : (fun p : Plane =>
      (fderiv ℝ (mixedFluxX u v) p) (1, 0) +
        (fderiv ℝ (mixedFluxY u v) p) (0, 1)) =
      fun p => mixedEnergy u v p + u p * laplace v p := funext (divergence_mixedFlux hu hv)
  rw [he] at h
  exact h

end ArithCoh.Archimedean.WentworthCollar
end
