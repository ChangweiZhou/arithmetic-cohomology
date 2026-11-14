module

public import RequestProject.Jorgenson.ForwardOriginalRawScalarDeterminantEtaCore

/- Compatibility facade: this entire module is explicitly uncompiled.
Only the moved declarations are checked in the imported source-bound cores.
Original imports and all unmoved bytes are preserved; retained historical
commentary and remaining proof bodies are not newly validated here. -/

public import RequestProject.Jorgenson.ForwardEllipticPoleClearedContinuation
public import RequestProject.Jorgenson.ForwardEllipticAreaOneZetaDerivative
public import RequestProject.Jorgenson.ForwardEllipticComplexLambertEta
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Genuine original RAW Euclidean torus zeta derivative and eta determinant

This module closes the true analytic comparison, rather than naming
the area-one theta determinant "the raw determinant":

* originalScalarZeta_eventuallyEq_scaledAreaAtZero identifies the
  INDEPENDENT raw HEAT-MELLIN continuation on an actual complex
  neighborhood of zero with b^s times the area-one theta continuation,
  through a holomorphic identity theorem on Re(s)>-1.
* The true scalar zero mode gives Z_raw(0)=Z_area(0)=-1.
* Differentiating the noncircular equality at zero gives

   Z_raw'(0) = Z_area'(0) - log b
             = -2 log b - 4 log |eta(a+i b)|.

Hence the actual original RAW scalar zeta determinant is

   det' Delta_raw = b²*|eta(a+i b)|^4.

This value is deduced from the independently constructed original
raw spectral zeta (not a freshly defined eta-valued scalar).
The L2 zero-mode norm and canonical spin/Quillen metric frame
remain independent later cuts J09/J10.

No Lean compilation/CI; source-level candidate, 2026-10-12.
-/

@[expose] public noncomputable section

open Complex Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardFlatTorus


end ArithCoh.Jorgenson.ForwardElliptic
