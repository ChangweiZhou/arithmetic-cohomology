module

public import RequestProject.Archimedean.WentworthCollarDifferential

set_option autoImplicit false

/-! Actual Cartesian mixed flux and Green integrand for two independent fields. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar

/-- The actual Euclidean gradient pairing of two real fields. -/
def mixedEnergy (u v : Plane → ℝ) (p : Plane) : ℝ :=
  dx u p * dx v p + dy u p * dy v p

def mixedFluxX (u v : Plane → ℝ) (p : Plane) : ℝ := u p * dx v p

def mixedFluxY (u v : Plane → ℝ) (p : Plane) : ℝ := u p * dy v p

theorem mixedEnergy_symm (u v : Plane → ℝ) (p : Plane) :
    mixedEnergy u v p = mixedEnergy v u p := by
  unfold mixedEnergy
  ring

theorem contDiff_mixedFluxX {u v : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) : ContDiff ℝ 1 (mixedFluxX u v) :=
  (hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mul (contDiff_dx hv)

theorem contDiff_mixedFluxY {u v : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) : ContDiff ℝ 1 (mixedFluxY u v) :=
  (hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mul (contDiff_dy hv)

/-- The actual divergence of u grad(v), retaining the unequal fields and Laplacian. -/
theorem divergence_mixedFlux {u v : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (p : Plane) :
    dx (mixedFluxX u v) p + dy (mixedFluxY u v) p =
      mixedEnergy u v p + u p * laplace v p := by
  have hdu := (hu.differentiable (by norm_num)).differentiableAt (x := p)
  have hdx := ((contDiff_dx hv).differentiable (by norm_num)).differentiableAt (x := p)
  have hdy := ((contDiff_dy hv).differentiable (by norm_num)).differentiableAt (x := p)
  change (fderiv ℝ (fun q => u q * dx v q) p) (1, 0) +
      (fderiv ℝ (fun q => u q * dy v q) p) (0, 1) = _
  rw [fderiv_fun_mul hdu hdx, fderiv_fun_mul hdu hdy]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change u p * dx (dx v) p + dx v p * dx u p +
      (u p * dy (dy v) p + dy v p * dy u p) = _
  unfold mixedEnergy laplace
  ring

end ArithCoh.Archimedean.WentworthCollar
end
