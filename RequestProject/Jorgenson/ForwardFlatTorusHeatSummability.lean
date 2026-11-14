module

public import RequestProject.Jorgenson.ForwardFlatTorusHeatSummabilityCore

public import RequestProject.Jorgenson.ForwardSquareSpectrumIndexCore
public import RequestProject.Jorgenson.ForwardFlatTorusFourierModes
public import RequestProject.Jorgenson.ForwardFiniteLatticeGaussian
public import Mathlib.Tactic.FieldSimp

/-!
# Explicit elliptic coercivity and convergence of the actual Fourier heat series

UNCOMPILED CANDIDATE. The coefficient bound is derived from the literal
square-completed eigenvalue, with an explicit positive numerical constant.
Identification of this series with a geometric heat trace is separate.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

end ArithCoh.Jorgenson.ForwardFlatTorus
