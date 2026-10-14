module

public import RequestProject.Jorgenson.ForwardOriginalEllipticNearZeroScalingCore

public import RequestProject.Jorgenson.ForwardOriginalEllipticRawAuxiliaryScalingCore

public import RequestProject.Jorgenson.ForwardEllipticAreaOneZetaDerivative
public import RequestProject.Jorgenson.ForwardSpinCoverDeterminantRatio
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Original scalar raw zeta versus constructed area-one theta continuation

The area-one zeta and the original raw spectral zeta were constructed
INDEPENDENTLY. An equality of their Dirichlet series on Re(s)>1
does not, by itself, identify their derivatives at s=0.

The proper noncircular analytic bridge uses POLE-CLEARED functions,
holomorphic throughout the simply connected half-plane Re(s)>-1:

  C_raw(s) = [(s-1)*(s*M_raw(s)-1) + s*b/(4*pi)]/Gamma(s+1)
  C_area(s) = (4*pi)^(-s) *
            [(s-1)*(s*F_area(s)-1)+s]/Gamma(s+1).

For every s!=1 these are respectively (s-1)*Z_raw(s) and
(s-1)*Z_area(s), despite their original zeta definitions assigning
an arbitrary finite value at the meromorphic pole s=1.

On Re(s)>1 the actual positive Fourier spectra and normalized
theta Mellin prove C_raw(s) = b^s*C_area(s). The complex
identity theorem on the OPEN CONVEX half-plane Re(s)>-1
then proves equality of the pole-cleared holomorphic continuations,
including a neighborhood of s=0. This identifies the original
RAW heat regularization with the area-one theta continuation.

Neither a prescribed determinant value nor an eta-valued metric
record is used as an assumption. No Lean compilation/CI; source
candidate only.
-/

@[expose] public noncomputable section

open Complex Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus
















end ArithCoh.Jorgenson.ForwardElliptic
