module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianKernel

/-! # Literal Gaussian bridge factorization for pointwise perturbation bounds

The identity concerns actual densities, and supplies exact spatial convolution
before any shifted positive-potential Dyson estimate is invoked.
-/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialGaussianBridgeTime (t s : ℝ) : ℝ := t * s / (t + s)
def radialGaussianBridgeCenter (t s x y : ℝ) : ℝ := (s * x + t * y) / (t + s)

theorem radialGaussianBridgeTime_pos {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    0 < radialGaussianBridgeTime t s := div_pos (mul_pos ht hs) (add_pos ht hs)

theorem radialGaussianKernel_bridge {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y z : ℝ) :
    radialGaussianKernel t x z * radialGaussianKernel s z y =
      radialGaussianKernel (t + s) x y *
        radialGaussianKernel (radialGaussianBridgeTime t s) (radialGaussianBridgeCenter t s x y) z := by
  let v := radialGaussianBridgeTime t s
  let m := radialGaussianBridgeCenter t s x y
  have hv : 0 < v := radialGaussianBridgeTime_pos ht hs
  have hsum := add_pos ht hs
  have hnormal : Real.sqrt (4 * Real.pi * t) * Real.sqrt (4 * Real.pi * s) =
      Real.sqrt (4 * Real.pi * (t + s)) * Real.sqrt (4 * Real.pi * v) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi * t),
      ← Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi * (t + s))]
    congr 1
    dsimp only [v,radialGaussianBridgeTime]
    field_simp
  have hnorm : (Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.sqrt (4 * Real.pi * s))⁻¹ =
      (Real.sqrt (4 * Real.pi * (t + s)))⁻¹ * (Real.sqrt (4 * Real.pi * v))⁻¹ := by
    simp only [← one_div,one_div_mul_one_div,hnormal]
  have hexponent : -(z - x) ^ 2 / (4 * t) - (y - z) ^ 2 / (4 * s) =
      -(y - x) ^ 2 / (4 * (t + s)) - (z - m) ^ 2 / (4 * v) := by
    dsimp only [m,v,radialGaussianBridgeTime,radialGaussianBridgeCenter]
    field_simp
    ring
  have hexp : Real.exp (-(z - x) ^ 2 / (4 * t)) * Real.exp (-(y - z) ^ 2 / (4 * s)) =
      Real.exp (-(y - x) ^ 2 / (4 * (t + s))) * Real.exp (-(z - m) ^ 2 / (4 * v)) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    simpa only [sub_eq_add_neg, neg_div] using hexponent
  have hprod (a b c d A B C D : ℝ) (hab : a * b = c * d) (hAB : A * B = C * D) :
      a * A * (b * B) = c * C * (d * D) := by
    calc
      _ = (a * b) * (A * B) := by ring
      _ = (c * d) * (C * D) := by rw [hab,hAB]
      _ = _ := by ring
  rw [radialGaussianKernel_formula ht,radialGaussianKernel_formula hs,
    radialGaussianKernel_formula hsum,radialGaussianKernel_formula hv]
  exact hprod _ _ _ _ _ _ _ _ hnorm hexp

theorem radialGaussianKernel_product_integrable {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : ℝ) :
    Integrable (fun z => radialGaussianKernel t x z * radialGaussianKernel s z y) := by
  have he : (fun z => radialGaussianKernel t x z * radialGaussianKernel s z y) =
      fun z => radialGaussianKernel (t + s) x y *
        radialGaussianKernel (radialGaussianBridgeTime t s) (radialGaussianBridgeCenter t s x y) z :=
    funext (radialGaussianKernel_bridge ht hs x y)
  rw [he]
  exact (radialGaussianKernel_row_integrable _ _).const_mul _

/-- Exact pointwise spatial convolution of the actual variance-2t densities. -/
theorem radialGaussianKernel_spatial_convolution {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : ℝ) :
    (∫ z, radialGaussianKernel t x z * radialGaussianKernel s z y) =
      radialGaussianKernel (t + s) x y := by
  have he : (fun z => radialGaussianKernel t x z * radialGaussianKernel s z y) =
      fun z => radialGaussianKernel (t + s) x y *
        radialGaussianKernel (radialGaussianBridgeTime t s) (radialGaussianBridgeCenter t s x y) z :=
    funext (radialGaussianKernel_bridge ht hs x y)
  rw [he,integral_const_mul,radialGaussianKernel_row_mass (radialGaussianBridgeTime_pos ht hs),mul_one]

end ArithCoh.Jorgenson.Degeneration.Spin
