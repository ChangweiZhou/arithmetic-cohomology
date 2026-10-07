module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymBoundaryAnalytic

/-- Actual polar logarithmic coordinate `u=exp(x+iθ)`. -/
def polarCoordinate (x θ : ℝ) : ℂ := Complex.exp ((x : ℂ)+(θ : ℂ)*Complex.I)

theorem polarCoordinate_ne_zero (x θ : ℝ) : polarCoordinate x θ ≠ 0 :=
  Complex.exp_ne_zero _

theorem polarCoordinate_x_deriv (x θ : ℝ) :
    HasDerivAt (fun y : ℝ => polarCoordinate y θ) (polarCoordinate x θ) x := by
  simpa [polarCoordinate] using
    (((hasDerivAt_id (x : ℂ)).add_const ((θ : ℂ)*Complex.I)).cexp).comp_ofReal

theorem polarCoordinate_angle_deriv (x θ : ℝ) :
    HasDerivAt (fun y : ℝ => polarCoordinate x y) (polarCoordinate x θ*Complex.I) θ := by
  simpa [polarCoordinate] using
    ((((hasDerivAt_id (θ : ℂ)).mul_const Complex.I).const_add (x : ℂ)).cexp).comp_ofReal

/-- The two local coordinates satisfy the actual plumbing equation. -/
theorem polarCoordinate_plumbing (s x θ : ℝ) :
    polarCoordinate x θ * polarCoordinate (-s-x) (-θ) = (Real.exp (-s) : ℂ) := by
  unfold polarCoordinate
  rw [← Complex.exp_add]
  rw [show ((x : ℂ)+(θ : ℂ)*Complex.I)+
      (((-s-x : ℝ) : ℂ)+((-θ : ℝ) : ℂ)*Complex.I) = (-s : ℂ) by push_cast; ring]
  simpa only [Complex.ofReal_neg] using (Complex.ofReal_exp (-s)).symm

/-- Oriented area density of the actual differential `du/u` in these
coordinates: Im(conj(∂x u/u)·(∂θ u/u)). This is the `(i/2)` wedge density. -/
def logarithmicHodgeDensity (x θ : ℝ) : ℝ :=
  ((star (deriv (fun y : ℝ => polarCoordinate y θ) x / polarCoordinate x θ)) *
    (deriv (fun y : ℝ => polarCoordinate x y) θ / polarCoordinate x θ)).im

theorem logarithmicHodgeDensity_eq_one (x θ : ℝ) : logarithmicHodgeDensity x θ = 1 := by
  unfold logarithmicHodgeDensity
  rw [(polarCoordinate_x_deriv x θ).deriv,(polarCoordinate_angle_deriv x θ).deriv]
  simp [polarCoordinate_ne_zero,mul_div_cancel_left₀]

end ArithCoh.Parshin.PrymBoundaryAnalytic
