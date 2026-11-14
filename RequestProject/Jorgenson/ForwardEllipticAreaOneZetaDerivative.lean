module

public import RequestProject.Jorgenson.ForwardOriginalAuxiliaryZetaDerivativeCore

/- Compatibility facade: this entire module is explicitly uncompiled.
Only the moved declarations are checked in the imported source-bound cores.
Original imports and all unmoved bytes are preserved; retained historical
commentary and remaining proof bodies are not newly validated here. -/

public import RequestProject.Jorgenson.ForwardOriginalEllipticAuxiliaryZetaCore

public import RequestProject.Jorgenson.ForwardEllipticAreaOneMellinFinitePartEta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Genuine arbitrary-tau unit-area scalar spectral zeta derivative

The input is the area-one theta constructed from ORIGINAL Fourier
heat, not an ad hoc "eta determinant" function.

For F(s) the entire regular part of the genuine theta Mellin,
define the regularization explicitly from its analytic continuation:

 Z_area(s)=(4*pi)^(-s) *
          [s*F(s)-1-s/(1-s)]/Gamma(s+1).

We prove independently Z_area(0)=-1, its identification with
the true theta Mellin on the convergence half-plane and, through
the genuine derivative at zero,

 Z_area'(0)=F(1)-1+log(4*pi)-EulerGamma
           =-log(b)-4*log|eta(a+i*b)|.

This is the *unit-area* scalar Laplacian normalization.
The independently heat-defined RAW scalar zeta must still be
connected to it with the exact b^s metric rescaling before
declaring the genuine raw determinant b²|eta|⁴.

No Lean/Lake/CI; source-level mathematical candidate.
-/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardFlatTorus


/-- A determinant defined from the TRUE regularized derivative
without prescribing the eta value. This is the area-one spectral
candidate awaiting analytic identification with the raw operator. -/
def originalAreaOneRegularizedDeterminant
    (a b : ℝ) (hb : 0 < b) : ℂ :=
  Complex.exp (-deriv (originalAreaOneRegularizedZeta a b hb) 0)

theorem originalAreaOneRegularizedDeterminant_eq_etaLog
    (a b : ℝ) (hb : 0 < b) :
    originalAreaOneRegularizedDeterminant a b hb =
      Complex.exp (((Real.log b : ℝ) : ℂ) +
        4*((Real.log
          ‖ModularForm.eta (originalEllipticTau a b)‖ : ℝ) : ℂ)) := by
  rw [originalAreaOneRegularizedDeterminant,
    originalAreaOneRegularizedZeta_deriv_zero_eta a b hb]
  congr 1
  ring

end ArithCoh.Jorgenson.ForwardElliptic
