module

public import RequestProject.Archimedean.WentworthPlumbingBalancedAngularSeam
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# Actual balanced plumbing radii and physical radial-normal scaling

For EVERY nonzero original complex plumbing parameter t, set
  r=sqrt(|t|).
The literal holomorphic overlap z_- = t/z_+ maps the physical
Euclidean circle |z_+|=r onto the SAME-radius circle |z_-|=r.

The complex Jacobian -t/z_+² therefore has absolute norm one
ON THE BALANCED SEAM. This does not mean that the total compact
Arakelov metrics on the two sides agree: it is an exact statement
about the local Euclidean coordinate metrics used in the W08
neck comparison.

For log radii x_+=log|z_+| and x_-=log|z_-|,
 x_- = log|t| - x_+,
so the angular and logarithmic radial orientations reverse,
while physical outward normal derivatives on the two compact
exteriors both have their own -r^{-1} d/dx_± convention.

No global smoothing family, generalized gluing theorem or zeta
determinant is inferred. SOURCE ONLY, no Lean/lake compilation.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

/-- Radius of the balanced neck separating boundary in the
ORIGINAL Euclidean complex local plumbing coordinates. -/
noncomputable def balancedRadius (t : ℂ) : ℝ :=
  Real.sqrt ‖t‖

theorem balancedRadius_pos (t : ℂ) (ht : t ≠ 0) :
    0 < balancedRadius t := by
  unfold balancedRadius
  exact Real.sqrt_pos.mpr (norm_pos_iff.mpr ht)

theorem balancedRadius_sq (t : ℂ) :
    (balancedRadius t)^2 = ‖t‖ := by
  unfold balancedRadius
  exact Real.sq_sqrt (norm_nonneg t)

/-- The true plumbing involution maps a BALANCED circle onto
itself in the actual complex coordinate norm. -/
theorem plumbingExchange_balanced_norm
    (t z : ℂ) (ht : t ≠ 0)
    (hz : ‖z‖ = balancedRadius t) :
    ‖plumbingExchange t z‖ = balancedRadius t := by
  have hr : 0 < balancedRadius t :=
    balancedRadius_pos t ht
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    simp only [norm_zero] at hz
    linarith
  rw [plumbingExchange, norm_div, hz]
  apply (div_eq_iff (ne_of_gt hr)).mpr
  calc
    ‖t‖ = (balancedRadius t)^2 := (balancedRadius_sq t).symm
    _ = balancedRadius t * balancedRadius t := pow_two _

/-- The exact Jacobian from the original transition
d z_minus/d z_plus = -t/z_plus² has unit complex norm on
the balanced physical seam. This is a local Euclidean
arclength result, NOT a global conformal-metric theorem. -/
theorem plumbing_jacobian_balanced_norm_one
    (t z : ℂ) (ht : t ≠ 0)
    (hz : ‖z‖ = balancedRadius t) :
    ‖-t/z^2‖ = 1 := by
  have hr : balancedRadius t ≠ 0 :=
    ne_of_gt (balancedRadius_pos t ht)
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    simp only [norm_zero] at hz
    exact hr hz.symm
  rw [norm_div, norm_neg, norm_pow, hz]
  have hsq : (balancedRadius t)^2 = ‖t‖ :=
    balancedRadius_sq t
  rw [hsq]
  exact div_self (norm_ne_zero_iff.mpr ht)

/-- The ORIGINAL logarithmic radial coordinate transport
determined by zw=t; there is no independently selected
linear rescaling of the second collar coordinate. -/
def radialLogExchange (t : ℂ) (x : ℝ) : ℝ :=
  Real.log ‖t‖ - x

/-- Angular sewing and log-radial sewing are BOTH
orientation reversing; the latter has derivative exactly -1. -/
theorem radialLogExchange_hasDerivAt
    (t : ℂ) (x : ℝ) :
    HasDerivAt (radialLogExchange t) (-1) x := by
  unfold radialLogExchange
  convert (hasDerivAt_const x (Real.log ‖t‖)).sub
    (hasDerivAt_id x) using 1 <;> ring

/-- The exact original holomorphic plumbing relation reproduces
the logarithmic radial reflection for all nonzero coordinates. -/
theorem plumbingExchange_log_norm
    (t z : ℂ) (ht : t ≠ 0) (hz : z ≠ 0) :
    Real.log ‖plumbingExchange t z‖ =
      radialLogExchange t (Real.log ‖z‖) := by
  rw [plumbingExchange, norm_div]
  exact Real.log_div (norm_ne_zero_iff.mpr ht)
    (norm_ne_zero_iff.mpr hz)

/-- A real smooth radial scalar pulled back along the genuine
logarithmic plumbing reflection has reversed derivative,
including the sign relevant to the outward normal. -/
theorem radialLogExchange_chain_derivative
    (t : ℂ) (F : ℝ → ℝ) (x d : ℝ)
    (hF : HasDerivAt F d (radialLogExchange t x)) :
    HasDerivAt (fun y => F (radialLogExchange t y)) (-d) x := by
  convert hF.comp x (radialLogExchange_hasDerivAt t x) using 1 <;> ring

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
