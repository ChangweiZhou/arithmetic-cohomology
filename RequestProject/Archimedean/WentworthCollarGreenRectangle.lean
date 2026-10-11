module

public import RequestProject.Archimedean.WentworthCollarDifferential
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

set_option autoImplicit false

/-!
# A genuine Green identity with boundary terms

Apply the actual planar divergence theorem to `u ∇u`, whose divergence was
computed from real Fréchet derivatives. All four rectangle boundary terms
are retained. The only input is actual C² regularity; no Green equation or
positivity is supplied as data.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open MeasureTheory Set

private theorem continuous_divergence {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (fun p : Plane =>
      (fderiv ℝ (fluxX u) p) (1, 0) + (fderiv ℝ (fluxY u) p) (0, 1)) :=
  (((contDiff_fluxX hu).continuous_fderiv (by norm_num)).clm_apply continuous_const).add
    (((contDiff_fluxY hu).continuous_fderiv (by norm_num)).clm_apply continuous_const)

/-- Green's first identity on a genuine flat rectangle with the outward-normal
signs on all four sides. The measure is actual product Lebesgue measure. -/
theorem rectangle_green {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (a b : Plane) (hab : a ≤ b) :
    (∫ p in Icc a b, energy u p + u p * laplace u p) =
      (((∫ x in a.1..b.1, fluxY u (x, b.2)) -
          ∫ x in a.1..b.1, fluxY u (x, a.2)) +
        ∫ θ in a.2..b.2, fluxX u (b.1, θ)) -
        ∫ θ in a.2..b.2, fluxX u (a.1, θ) := by
  have hx := contDiff_fluxX hu
  have hy := contDiff_fluxY hu
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fluxX u) (fluxY u) (fderiv ℝ (fluxX u)) (fderiv ℝ (fluxY u)) a b hab
    hx.continuous.continuousOn hy.continuous.continuousOn
    (fun p _ => ((hx.differentiable (by norm_num)) p).hasFDerivAt)
    (fun p _ => ((hy.differentiable (by norm_num)) p).hasFDerivAt)
    (continuous_divergence hu).continuousOn.integrableOn_Icc
  have heq : (fun p : Plane =>
      (fderiv ℝ (fluxX u) p) (1, 0) + (fderiv ℝ (fluxY u) p) (0, 1)) =
      fun p => energy u p + u p * laplace u p := funext (divergence_flux hu)
  rw [heq] at h
  exact h

end ArithCoh.Archimedean.WentworthCollar

end
