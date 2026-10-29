module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianIntegralSemigroup
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianStrongInitial

/-! # Composition of the actual Gaussian L² integral operators -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialGaussianOperator_comp_test {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (f : RadialTest) :
    radialGaussianOperator t ht (radialGaussianOperator s hs (testL2 f)) =
      radialGaussianOperator (t + s) (add_pos ht hs) (testL2 f) := by
  let F : ℝ →ᵇ ℂ := f
  have hi (a x : ℝ) : (∫ y, (radialGaussianKernel a x y : ℂ) * testL2 f y) =
      ∫ y, (radialGaussianKernel a x y : ℂ) * f y :=
    integral_congr_ae ((coeFn_testL2 f).mono fun y hy =>
      congrArg (fun z : ℂ => (radialGaussianKernel a x y : ℂ) * z) hy)
  have hh : (radialGaussianOperator s hs (testL2 f) : ℝ → ℂ) =ᵐ[volume]
      fun y => ∫ z, (radialGaussianKernel s y z : ℂ) * f z := by
    filter_upwards [radialGaussianOperator_ae s hs (testL2 f)] with y hy
    rw [hy, hi]
  apply Lp.ext
  filter_upwards [radialGaussianOperator_ae t ht (radialGaussianOperator s hs (testL2 f)),
    radialGaussianOperator_ae (t + s) (add_pos ht hs) (testL2 f)] with x h1 h2
  rw [h1, h2, hi]
  calc
    _ = ∫ y, (radialGaussianKernel t x y : ℂ) *
        (∫ z, (radialGaussianKernel s y z : ℂ) * f z) :=
      integral_congr_ae (hh.mono fun y hy => congrArg (fun z : ℂ => (radialGaussianKernel t x y : ℂ) * z) hy)
    _ = _ := radialGaussian_integral_semigroup ht hs x F

theorem radialGaussianOperator_comp {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (u : RadialL2) :
    radialGaussianOperator t ht (radialGaussianOperator s hs u) =
      radialGaussianOperator (t + s) (add_pos ht hs) u := by
  exact congrFun (denseRange_testL2.equalizer
    ((radialGaussianOperator t ht).continuous.comp (radialGaussianOperator s hs).continuous)
    (radialGaussianOperator (t + s) (add_pos ht hs)).continuous
    (funext (radialGaussianOperator_comp_test ht hs))) u

end ArithCoh.Jorgenson.Degeneration.Spin
