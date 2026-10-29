module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveDysonEquation

/-! Exact shifted integral equation of the actual convergent Gaussian series. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialShiftedGaussianKernel (M t x y : ℝ) : ℝ :=
  Real.exp (-M * t) * radialGaussianKernel t x y

theorem radialShiftedGaussianKernel_exponential_split (M t u : ℝ) :
    Real.exp (-M * (t * (1 - u))) * Real.exp (-M * (t * u)) = Real.exp (-M * t) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem radialPositiveDysonKernel_shifted_equation (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    radialPositiveDysonKernel ℓ k t x y =
      radialShiftedGaussianKernel (radialPotentialBound ℓ k) t x y +
        t * ∫ u in Ioo (0 : ℝ) 1, ∫ z,
          radialShiftedGaussianKernel (radialPotentialBound ℓ k) (t * (1 - u)) x z *
            radialPositiveWeight ℓ k z * radialPositiveDysonKernel ℓ k (t * u) z y := by
  let M := radialPotentialBound ℓ k
  have he (u z : ℝ) :
      radialShiftedGaussianKernel M (t * (1 - u)) x z * radialPositiveWeight ℓ k z *
        radialPositiveDysonKernel ℓ k (t * u) z y =
      Real.exp (-M * t) * (radialGaussianKernel (t * (1 - u)) x z * radialPositiveWeight ℓ k z *
        radialPositiveDysonSum ℓ k (t * u) z y) := by
    change (Real.exp (-M * (t * (1 - u))) * radialGaussianKernel (t * (1 - u)) x z) *
        radialPositiveWeight ℓ k z * (Real.exp (-M * (t * u)) * radialPositiveDysonSum ℓ k (t * u) z y) = _
    calc
      _ = (Real.exp (-M * (t * (1 - u))) * Real.exp (-M * (t * u))) *
          (radialGaussianKernel (t * (1 - u)) x z * radialPositiveWeight ℓ k z *
            radialPositiveDysonSum ℓ k (t * u) z y) := by ring
      _ = _ := by rw [radialShiftedGaussianKernel_exponential_split]
  change Real.exp (-M * t) * radialPositiveDysonSum ℓ k t x y =
    radialShiftedGaussianKernel M t x y + t * ∫ u in Ioo (0 : ℝ) 1, ∫ z,
      radialShiftedGaussianKernel M (t * (1 - u)) x z * radialPositiveWeight ℓ k z *
        radialPositiveDysonKernel ℓ k (t * u) z y
  simp_rw [he,integral_const_mul]
  change Real.exp (-M * t) * radialPositiveDysonSum ℓ k t x y =
    Real.exp (-M * t) * radialGaussianKernel t x y + t * (Real.exp (-M * t) * _)
  rw [radialPositiveDysonSum_equation ℓ k hℓ ht x y]
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
