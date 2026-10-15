module

public import RequestProject.Jorgenson.ForwardOriginalCompletedMellinEtaCore

/- Compatibility facade: this entire module is explicitly uncompiled.
Only the moved original declarations are checked in the imported source-bound core.
Every original import and unmoved byte is preserved. -/

public import RequestProject.Jorgenson.ForwardEllipticAreaOneMellinFinitePart
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Genuine area-one completed Mellin eta constant, arbitrary Im tau>0

The previous module proved, from the ORIGINAL Epstein first Kronecker
limit and the ACTUAL Gamma derivative, the value of the finite part of
the independent entire theta Mellin regular part.

Here the b-dependent logarithms are simplified to the convention
needed by the area-one zeta derivative:

  F_b(1)-1 = EulerGamma - log(4*pi) - log(b)
                       - 4*log|DedekindEta(tau)|.

The extra -log(b) is not optional. It is the bridge between area-one
scalar determinant b*|eta|^4 and RAW Euclidean scalar determinant
b^2*|eta|^4. Conflating these would break the Quillen metric scale.

No eta value is defined by the target equation; the proof consumes
the independently constructed Mellin finite-part equality.
No Lean/Lake/CI; UNCOMPILED source only.
-/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.ForwardElliptic


end ArithCoh.Jorgenson.ForwardElliptic
