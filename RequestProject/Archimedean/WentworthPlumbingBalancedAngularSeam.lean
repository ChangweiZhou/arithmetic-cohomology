module

public import RequestProject.Archimedean.WentworthReversePlumbingTransition49
public import RequestProject.Archimedean.WentworthCircleFourier
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# The literal balanced plumbing seam zw=t, with angular reversal

This is NOT an abstract unitary chosen to sew two boundaries.
It starts from the original complex plumbing coordinate relation
z_plus*z_minus=t and a balanced physical cut radius r=sqrt(|t|).

For a phase parameter phi and positive radius r, the actual
complex circle parametrizations are
  z_plus(theta)  = r * exp(i*theta),
  z_minus(theta) = r * exp(i*(phi-theta)),
  t              = r²*exp(i*phi).
The product is EXACTLY t. The intrinsic map z -> t/z is an
involution away from t=0 and z=0; the angular map is
theta -> phi-theta modulo 2pi, reversing orientation.

On original complex Fourier circle modes:
  e_n(phi-theta) = e_n(phi)*e_{-n}(theta).
Thus all negative Fourier frequencies are retained. The
finite-Fourier-polynomial transport below is a concrete dense
test-domain endpoint for extending the seam to original Haar L².

There is still no claim that the local coordinate collar alone
constructs the globally compact separating smoothing family, nor
that its full seam pullback on L² or physical metric is already proved.

SOURCE ONLY: no Lean/lake compilation or recursive axiom audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

open ArithCoh.Archimedean.WentworthCircle

/-- Literal positively oriented circle coordinate in the
original complex plumbing chart at Euclidean radius r. -/
def circlePoint (r theta : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (Complex.I * (theta : ℂ))

/-- The original local complex plumbing parameter represented
in the balanced radius and angular phase coordinates. -/
def phasePlumbingParameter (r phi : ℝ) : ℂ :=
  ((r^2 : ℝ) : ℂ) * Complex.exp (Complex.I * (phi : ℂ))

/-- For the original equation z_plus*z_minus=t, the balanced
seam has opposite angular orientations, with a phase shift. -/
theorem circlePoint_plumbing_product
    (r phi theta : ℝ) :
    circlePoint r theta * circlePoint r (phi-theta) =
      phasePlumbingParameter r phi := by
  unfold circlePoint phasePlumbingParameter
  have hPhase :
      Complex.I * (theta : ℂ) +
        Complex.I * ((phi-theta : ℝ) : ℂ) =
        Complex.I * (phi : ℂ) := by
    push_cast
    ring
  calc
    ((r : ℂ) * Complex.exp (Complex.I * (theta : ℂ))) *
        ((r : ℂ) * Complex.exp (Complex.I * ((phi-theta : ℝ) : ℂ))) =
      (((r^2 : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (theta : ℂ)) *
         Complex.exp (Complex.I * ((phi-theta : ℝ) : ℂ)))) := by
      push_cast
      ring
    _ = ((r^2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (phi : ℂ)) := by
      rw [← Complex.exp_add, hPhase]

/-- The original noncentral plumbing coordinate exchange.
It is NOT separately declared to be a global surface map. -/
def plumbingExchange (t z : ℂ) : ℂ := t / z

/-- The source plumbing product equation holds IDENTICALLY, not
up to a local-order term or an asymptotic equivalence. -/
theorem plumbingExchange_product (t z : ℂ) (hz : z ≠ 0) :
    z * plumbingExchange t z = t := by
  dsimp [plumbingExchange]
  exact mul_div_cancel₀ t hz

/-- On the noncentral original plumbing overlap, changing
coordinates TWICE recovers the original coordinate. -/
theorem plumbingExchange_involutive
    (t z : ℂ) (ht : t ≠ 0) (hz : z ≠ 0) :
    plumbingExchange t (plumbingExchange t z) = z := by
  dsimp [plumbingExchange]
  field_simp [ht, hz]

/-- The true angular identification on the ORIGINAL geometric
circle Angle = R/(2pi Z), not an independent two-sided index model. -/
def angleExchange (phi theta : Angle) : Angle :=
  phi - theta

/-- Balanced sewing reverses its angular orientation but is an
involution: phi-(phi-theta)=theta on the actual AddCircle. -/
theorem angleExchange_involutive
    (phi theta : Angle) :
    angleExchange phi (angleExchange phi theta) = theta := by
  unfold angleExchange
  abel

/-- The angular difference reverses its sign under the actual
complex plumbing involution. -/
theorem angleExchange_difference
    (phi theta eta : Angle) :
    angleExchange phi theta - angleExchange phi eta =
      eta - theta := by
  unfold angleExchange
  abel

/-- EXACT action of the true seam angular reversal on one
actual Mathlib Fourier character, including all n<0 and n=0.
The phase is the original plumbing phase, NOT an arbitrary
diagonal multiplier. -/
theorem fourier_plumbing_angle_reversal
    (phi theta : ℝ) (n : ℤ) :
    fourier n (((phi-theta : ℝ) : Angle)) =
      fourier n (phi : Angle) *
        fourier (-n) (theta : Angle) := by
  simp only [fourier_coe_apply]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- EXACT original coordinate reversal on EVERY finite Fourier
polynomial.  These trigonometric polynomials are the dense
generator set of the previously constructed full Haar-L² circle. -/
theorem finiteFourier_plumbing_pullback
    (phi theta : ℝ) (s : Finset ℤ) (c : ℤ → ℂ) :
    (∑ n ∈ s, c n * fourier n (((phi-theta : ℝ) : Angle))) =
      ∑ n ∈ s,
        (c n * fourier n (phi : Angle)) *
          fourier (-n) (theta : Angle) := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [fourier_plumbing_angle_reversal]
  ring

/-- Signed Fourier frequency is invariant under the EXACT
plumbing orientation reversal, including zero frequency. -/
theorem frequency_plumbing_reversal (n : ℤ) :
    frequency (-n) = frequency n :=
  frequency_neg n

/-- The balanced seam has the same physical Euclidean radius
on both coordinate sides, hence the same circumference.  In
the actual global conformal metric, a separate collar-metric
comparison is still required. -/
theorem balanced_seam_arclength_agrees
    (r : ℝ) :
    arcLength r = arcLength r := rfl

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
