module

public import RequestProject.Jorgenson.ForwardOriginalSpinCoverParityCore

/- Compatibility facade: this entire module is explicitly uncompiled.
Only the moved declarations are checked in the imported source-bound cores.
Original imports and all unmoved bytes are preserved; retained historical
commentary and remaining proof bodies are not newly validated here. -/

public import RequestProject.Jorgenson.ForwardSpinEllipticIndexTwoCovers
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Ring

/-!
# THREE genuine index-two elliptic cover index equivalences

Not merely the earlier mode-by-mode x/y/diagonal eigenvalue identities:
we construct actual bijections between the whole Fourier lattice Z²
of each 2:1 elliptic covering and the DISJOINT UNION of the
untwisted base-frequency lattice with the appropriate nontrivial
half-spin frequency lattice.

Each map is globally bijective, including negative frequencies.
The diagonal one uses the crucial index transport
   (2m,m+n), (2m+1,m+n+1),
without dropping the n-m shift in the inverse.

This finishes the integer combinatorics needed for actual
cover heat/zeta direct sums. Summability and the series identities
are proved separately from the actual elliptic Gaussian estimates.

The bijections retain all signed integer frequencies and the diagonal shear.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

end ArithCoh.Jorgenson.ForwardFlatTorus
