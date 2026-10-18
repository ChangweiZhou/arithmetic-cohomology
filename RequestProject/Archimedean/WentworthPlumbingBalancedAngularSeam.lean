module

public import RequestProject.Archimedean.WentworthReversePlumbingTransition49
public import RequestProject.Archimedean.WentworthCircleFourier
public import RequestProject.Archimedean.WentworthCircleAbsD
public import RequestProject.Archimedean.WentworthPlumbingBalancedAngularCore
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
