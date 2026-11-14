module

public import RequestProject.Jorgenson.Degeneration.HyperbolicCylinder
public import RequestProject.Jorgenson.ForwardJorgensonCollar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Coordinate bridge to the existing plumbing collar model

For the already proved metric λ(a,s)²(ds²+dφ²), put
s(r) = -2 arctan(exp r)/a and φ = 2πθ. Then λ(a,s(r)) = a cosh r,
λ²(ds/dr)² = 1, and the metric is dr² + (2πa cosh r)²dθ².
The circumference parameter used in `HyperbolicCylinder` is therefore
ℓ = 2πa, exactly the core length in `ForwardJorgensonCollar`.
This is a coordinate change of the local model, not Wolpert's comparison
with a globally uniformized compact surface.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Cylinder

/-- Log-polar collar coordinate corresponding to signed distance r. -/
def collarCoordinate (a r : ℝ) : ℝ := -2 * Real.arctan (Real.exp r) / a

/-- Elementary half-angle identity that identifies the two conformal factors. -/
theorem sin_two_arctan_exp (r : ℝ) :
    Real.sin (2 * Real.arctan (Real.exp r)) = 1 / Real.cosh r := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hs : 0 < 1 + Real.exp r ^ 2 := by positivity
  have hsq := Real.sq_sqrt hs.le
  have hn := (Real.sqrt_pos.mpr hs).ne'
  rw [Real.cosh_eq, Real.exp_neg]
  have he := (Real.exp_pos r).ne'
  field_simp
  nlinarith [hsq]

/-- The coordinate change lands in the full collar interval. -/
theorem collarCoordinate_mem {a : ℝ} (ha : 0 < a) (r : ℝ) :
    collarCoordinate a r ∈ Set.Ioo (-Real.pi / a) 0 := by
  have hp := Real.arctan_pos.mpr (Real.exp_pos r)
  have hq := Real.arctan_lt_pi_div_two (Real.exp r)
  constructor
  · unfold collarCoordinate
    apply (div_lt_div_iff_of_pos_right ha).mpr
    linarith
  · unfold collarCoordinate
    exact div_neg_of_neg_of_pos (by linarith) ha

/-- The existing collar conformal factor becomes the Fermi warping factor. -/
theorem collar_lam_fermi {a : ℝ} (ha : a ≠ 0) (r : ℝ) :
    Collar.lam a (collarCoordinate a r) = a * Real.cosh r := by
  have h : -a * collarCoordinate a r = 2 * Real.arctan (Real.exp r) := by
    unfold collarCoordinate
    field_simp
  rw [Collar.lam, h, sin_two_arctan_exp]
  field_simp

/-- Derivative of the actual collar coordinate change. -/
theorem collarCoordinate_deriv {a : ℝ} (ha : a ≠ 0) (r : ℝ) :
    HasDerivAt (collarCoordinate a) (-1 / (a * Real.cosh r)) r := by
  convert ((Real.hasDerivAt_exp r).arctan.const_mul (-2)).div_const a using 1
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

/-- Radial component of the pulled-back collar metric is exactly dr². -/
theorem collar_radial_metric {a : ℝ} (ha : a ≠ 0) (r : ℝ) :
    Collar.lam a (collarCoordinate a r) ^ 2 * deriv (collarCoordinate a) r ^ 2 = 1 := by
  rw [collar_lam_fermi ha, (collarCoordinate_deriv ha r).deriv]
  field_simp

/-- Full metric bridge, with angular period one and circumference ℓ = 2πa. -/
theorem collar_metric_fermi {a : ℝ} (ha : a ≠ 0) (r u v : ℝ) :
    Collar.lam a (collarCoordinate a r) ^ 2 *
      ((deriv (collarCoordinate a) r * u) ^ 2 + (2 * Real.pi * v) ^ 2) =
        u ^ 2 + warp (2 * Real.pi * a) r ^ 2 * v ^ 2 := by
  have h := collar_radial_metric ha r
  rw [collar_lam_fermi ha] at h ⊢
  unfold warp
  nlinarith [h]

end ArithCoh.Jorgenson.Degeneration.Cylinder
