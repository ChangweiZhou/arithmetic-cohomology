module

public import RequestProject.Archimedean.WentworthScalarCoordinateLaplacian

set_option autoImplicit false

/-! The original half-normalized scalar dbar energy is exactly one quarter of
the real Cartesian Dirichlet energy used by the actual disk Green theorem. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean

/-- The factor 1/4 is computed from the actual derivative of a real scalar,
using the original half-normalized Wirtinger coefficient. -/
theorem localDbar_ofReal_normSq {u : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) :
    Complex.normSq (localDbar (fun w => (u w : ℂ)) z) =
      ((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z Complex.I) ^ 2) / 4 := by
  have hd : fderiv ℝ (fun w => (u w : ℂ)) z =
      Complex.ofRealCLM.comp (fderiv ℝ u z) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ u) z = _
    rw [fderiv_comp z Complex.ofRealCLM.differentiableAt hu, ContinuousLinearMap.fderiv]
  rw [localDbar, dbarCoefficient_apply, hd]
  change Complex.normSq ((2 : ℂ)⁻¹ *
    ((fderiv ℝ u z 1 : ℂ) + Complex.I * (fderiv ℝ u z Complex.I : ℂ))) = _
  rw [Complex.normSq_mul]
  norm_num [Complex.normSq, Complex.mul_re, Complex.mul_im]
  <;> ring

/-- The derivative of the explicit coordinate pullback in the x direction. -/
theorem dx_complexCoordinate {u : ℂ → ℝ} (hu : Differentiable ℝ u)
    (p : WentworthCollar.Plane) :
    WentworthCollar.dx (u ∘ WentworthCollar.complexCoordinate) p =
      fderiv ℝ u (WentworthCollar.complexCoordinate p) 1 := by
  rw [WentworthCollar.dx, fderiv_comp p (hu.differentiableAt)
    WentworthCollar.complexCoordinate.differentiableAt, ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.comp_apply, WentworthCollar.complexCoordinate_x]

/-- The derivative of the explicit coordinate pullback in the y direction. -/
theorem dy_complexCoordinate {u : ℂ → ℝ} (hu : Differentiable ℝ u)
    (p : WentworthCollar.Plane) :
    WentworthCollar.dy (u ∘ WentworthCollar.complexCoordinate) p =
      fderiv ℝ u (WentworthCollar.complexCoordinate p) Complex.I := by
  rw [WentworthCollar.dy, fderiv_comp p (hu.differentiableAt)
    WentworthCollar.complexCoordinate.differentiableAt, ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.comp_apply, WentworthCollar.complexCoordinate_y]

/-- Exact energy normalization between the original complex scalar dbar and
the literal real-coordinate energy density. -/
theorem localDbar_ofReal_normSq_eq_quarter_cartesian_energy {u : ℂ → ℝ}
    (hu : Differentiable ℝ u) (p : WentworthCollar.Plane) :
    Complex.normSq (localDbar (fun w => (u w : ℂ)) (WentworthCollar.complexCoordinate p)) =
      WentworthCollar.energy (u ∘ WentworthCollar.complexCoordinate) p / 4 := by
  rw [localDbar_ofReal_normSq hu.differentiableAt, WentworthCollar.energy,
    dx_complexCoordinate hu, dy_complexCoordinate hu]

end ArithCoh.Archimedean
end
