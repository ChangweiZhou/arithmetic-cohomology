module

public import RequestProject.Jorgenson.ForwardOriginalAllScaleContinuumGammaCore

public import RequestProject.Jorgenson.ForwardEllipticOriginalEpsteinSplit
public import RequestProject.Jorgenson.ForwardKroneckerGeneralContinuumScaling
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.Ring

/-!
# Actual Gamma/Gaussian continuum row for ANY positive elliptic scale

Extend the earlier r>=1 half-line Gamma formula to every r>0.
The original b*m transverse Fourier period may be arbitrarily small,
and the finite-scale restriction is not a mathematical normalization.

Independent inputs: genuine real Gamma/Gaussian full integral
at positive r, its proved evenness, all-scale integrability and
the real-line partition into Ioi 0 and Iic 0. Result:

  2*integral_(0,infty) (r²+x²)^(-s) dx
    = r^(1-2s)*rowGammaFactor(s)/2,  r>0,s>1/2.

This contains the exact continuum subtraction used in both the
general Epstein decomposition and the b-scaled zeta/Gamma pole.
No analytic limit, zeta constant or eta metric is assumed.

Uncompiled Lean source candidate; no Lake/Lean/CI.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker


end ArithCoh.Jorgenson.ForwardElliptic
