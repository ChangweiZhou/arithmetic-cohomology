module
public import RequestProject.Jorgenson.Degeneration.HyperbolicCylinder
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

/-! # Global Fermi coordinates on the actual upper half-plane

The original Poincaré pullback map is globally invertible. Its angular deck action
is the actual hyperbolic dilation already proved in `HyperbolicCylinder.deck`.
-/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Cylinder

def radialCoordinate (z : UpperHalfPlane) : ℝ := Real.arsinh (z.re / z.im)

def angularCoordinate (ℓ : ℝ) (z : UpperHalfPlane) : ℝ :=
  Real.log (z.im * Real.cosh (radialCoordinate z)) / ℓ

theorem point_ratio (ℓ r θ : ℝ) : (point ℓ r θ).re / (point ℓ r θ).im = Real.sinh r := by
  rw [point_re, point_im]
  unfold x y
  field_simp

theorem radialCoordinate_point (ℓ r θ : ℝ) : radialCoordinate (point ℓ r θ) = r := by
  rw [radialCoordinate, point_ratio, Real.arsinh_sinh]

theorem angularCoordinate_point {ℓ : ℝ} (hℓ : ℓ ≠ 0) (r θ : ℝ) :
    angularCoordinate ℓ (point ℓ r θ) = θ := by
  rw [angularCoordinate, radialCoordinate_point, point_im, y,
    div_mul_cancel₀ _ (Real.cosh_pos r).ne', Real.log_exp]
  exact mul_div_cancel_left₀ θ hℓ

theorem point_coordinates {ℓ : ℝ} (hℓ : ℓ ≠ 0) (z : UpperHalfPlane) :
    point ℓ (radialCoordinate z) (angularCoordinate ℓ z) = z := by
  have hp : 0 < z.im * Real.cosh (radialCoordinate z) :=
    mul_pos z.im_pos (Real.cosh_pos _)
  have he : Real.exp (ℓ * angularCoordinate ℓ z) = z.im * Real.cosh (radialCoordinate z) := by
    unfold angularCoordinate
    rw [mul_div_cancel₀ _ hℓ, Real.exp_log hp]
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change x ℓ (radialCoordinate z) (angularCoordinate ℓ z) = z.re
    rw [x, he, radialCoordinate, Real.sinh_arsinh]
    field_simp
  · change y ℓ (radialCoordinate z) (angularCoordinate ℓ z) = z.im
    rw [y, he]
    exact mul_div_cancel_right₀ _ (Real.cosh_pos _).ne'

/-- The original pullback map is a genuine global coordinate equivalence. -/
def fermiEquiv (ℓ : ℝ) (hℓ : ℓ ≠ 0) : (ℝ × ℝ) ≃ UpperHalfPlane where
  toFun p := point ℓ p.1 p.2
  invFun z := (radialCoordinate z, angularCoordinate ℓ z)
  left_inv p := by
    apply Prod.ext
    · exact radialCoordinate_point ℓ p.1 p.2
    · exact angularCoordinate_point hℓ p.1 p.2
  right_inv := point_coordinates hℓ

theorem radialCoordinate_continuous : Continuous radialCoordinate :=
  Real.continuous_arsinh.comp (UpperHalfPlane.continuous_re.div
    UpperHalfPlane.continuous_im (fun z => z.im_pos.ne'))

theorem angularCoordinate_continuous (ℓ : ℝ) : Continuous (angularCoordinate ℓ) := by
  apply Continuous.div_const
  apply Continuous.log
  · exact UpperHalfPlane.continuous_im.mul (Real.continuous_cosh.comp radialCoordinate_continuous)
  · intro z
    exact (mul_pos z.im_pos (Real.cosh_pos _)).ne'

theorem point_continuous (ℓ : ℝ) : Continuous (fun p : ℝ × ℝ => point ℓ p.1 p.2) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun p : ℝ × ℝ => Complex.mk (x ℓ p.1 p.2) (y ℓ p.1 p.2))
  have hx : Continuous (fun p : ℝ × ℝ => x ℓ p.1 p.2) := by
    unfold x
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
      ((Real.continuous_sinh.comp continuous_fst).div
        (Real.continuous_cosh.comp continuous_fst) (fun p => (Real.cosh_pos p.1).ne'))
  have hy : Continuous (fun p : ℝ × ℝ => y ℓ p.1 p.2) := by
    unfold y
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).div
      (Real.continuous_cosh.comp continuous_fst) (fun p => (Real.cosh_pos p.1).ne')
  have hc : Continuous (fun p : ℝ × ℝ => (x ℓ p.1 p.2 : ℂ) + (y ℓ p.1 p.2 : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp hx).add ((Complex.continuous_ofReal.comp hy).mul continuous_const)
  convert hc using 1
  funext p
  apply Complex.ext <;> simp

/-- The global model is homeomorphic to the actual upper half-plane before quotienting. -/
def fermiHomeomorph (ℓ : ℝ) (hℓ : ℓ ≠ 0) : (ℝ × ℝ) ≃ₜ UpperHalfPlane where
  toEquiv := fermiEquiv ℓ hℓ
  continuous_toFun := point_continuous ℓ
  continuous_invFun := radialCoordinate_continuous.prodMk (angularCoordinate_continuous ℓ)

end ArithCoh.Jorgenson.Degeneration.Cylinder
