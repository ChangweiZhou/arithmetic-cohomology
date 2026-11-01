module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianKernel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The explicit free radial Gaussian satisfies the heat equation -/
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialGaussianExp (t x y : ℝ) : ℝ :=
  Real.exp (-Real.log (4 * Real.pi * t) / 2 - (y - x) ^ 2 / (4 * t))

theorem radialGaussianKernel_eq_exp {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    radialGaussianKernel t x y = radialGaussianExp t x y := by
  rw [radialGaussianKernel_formula ht]
  have hp : 0 < 4 * Real.pi * t := by positivity
  have he : (Real.sqrt (4 * Real.pi * t))⁻¹ = Real.exp (-Real.log (4 * Real.pi * t) / 2) := by
    rw [← Real.exp_log (inv_pos.mpr (Real.sqrt_pos.mpr hp)), Real.log_inv, Real.log_sqrt hp.le]
    congr 1
    ring
  rw [he, ← Real.exp_add]
  unfold radialGaussianExp
  congr 1
  ring

theorem radialGaussianExp_time_hasDerivAt {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s => radialGaussianExp s x y)
      (radialGaussianExp t x y * ((y - x) ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) t := by
  have hp : 4 * Real.pi * t ≠ 0 := ne_of_gt (by positivity)
  have hlog := ((hasDerivAt_id t).const_mul (4 * Real.pi)).log hp
  have hq := (hasDerivAt_const t (-(y - x) ^ 2)).div
    ((hasDerivAt_id t).const_mul 4) (by positivity)
  have hh := ((hlog.neg.div_const 2).add hq).exp
  convert hh using 1
  · funext s
    simp only [radialGaussianExp, id_eq, Pi.neg_apply, Pi.add_apply, Pi.div_apply]
    congr 1
    ring
  · unfold radialGaussianExp
    simp only [id_eq, Pi.neg_apply, Pi.add_apply, Pi.div_apply, sub_eq_add_neg, neg_div]
    field_simp [ht.ne', Real.pi_ne_zero]
    <;> ring

theorem radialGaussianKernel_time_hasDerivAt {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s => radialGaussianKernel s x y)
      (radialGaussianKernel t x y * ((y - x) ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) t := by
  rw [radialGaussianKernel_eq_exp ht]
  apply (radialGaussianExp_time_hasDerivAt ht x y).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  exact radialGaussianKernel_eq_exp hs x y

theorem radialGaussianKernel_spatial_hasDerivAt {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (radialGaussianKernel t x)
      (radialGaussianKernel t x y * (-(y - x) / (2 * t))) y := by
  have hq := (((hasDerivAt_id y).sub_const x).pow 2).neg.div_const (4 * t)
  have hh := ((hasDerivAt_const y (-Real.log (4 * Real.pi * t) / 2)).add hq).exp
  have he : radialGaussianKernel t x = radialGaussianExp t x :=
    funext (radialGaussianKernel_eq_exp ht x)
  rw [he]
  convert hh using 1
  · funext s
    simp only [radialGaussianExp, id_eq, Pi.neg_apply, Pi.add_apply, Pi.pow_apply]
    congr 1
    ring
  · unfold radialGaussianExp
    simp only [id_eq, Pi.neg_apply, Pi.add_apply, Pi.pow_apply, sub_eq_add_neg, neg_div]
    field_simp [ht.ne', Real.pi_ne_zero]
    <;> ring

theorem radialGaussianKernel_second_hasDerivAt {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun z => deriv (radialGaussianKernel t x) z)
      (radialGaussianKernel t x y * ((y - x) ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) y := by
  have he : (fun z => deriv (radialGaussianKernel t x) z) =
      fun z => radialGaussianKernel t x z * (-(z - x) / (2 * t)) :=
    funext (fun z => (radialGaussianKernel_spatial_hasDerivAt ht x z).deriv)
  rw [he]
  have hb := ((hasDerivAt_id y).sub_const x).neg.div_const (2 * t)
  convert (radialGaussianKernel_spatial_hasDerivAt ht x y).mul hb using 1
  simp only [id_eq, Pi.neg_apply]
  field_simp [ht.ne']
  <;> ring

/-- Pointwise free heat equation in the second spatial variable, with the exact
normalization corresponding to the original free radial Laplacian. -/
theorem radialGaussianKernel_heatEquation {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    deriv (fun s => radialGaussianKernel s x y) t =
      deriv (fun z => deriv (radialGaussianKernel t x) z) y := by
  rw [(radialGaussianKernel_time_hasDerivAt ht x y).deriv,
    (radialGaussianKernel_second_hasDerivAt ht x y).deriv]

/-- The same pointwise heat equation in the output variable of the integral kernel. -/
theorem radialGaussianKernel_output_heatEquation {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    deriv (fun s => radialGaussianKernel s x y) t =
      deriv (fun z => deriv (fun w => radialGaussianKernel t w y) z) x := by
  have he : (fun s => radialGaussianKernel s x y) = (fun s => radialGaussianKernel s y x) :=
    funext (fun s => radialGaussianKernel_symm s x y)
  have hs : (fun w => radialGaussianKernel t w y) = radialGaussianKernel t y :=
    funext (fun w => radialGaussianKernel_symm t w y)
  rw [he, hs]
  exact radialGaussianKernel_heatEquation ht y x

end ArithCoh.Jorgenson.Degeneration.Spin
