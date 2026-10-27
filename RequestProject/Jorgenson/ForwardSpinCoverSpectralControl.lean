module

public import RequestProject.Jorgenson.ForwardOriginalSpinCoverZeroModeCore
public import RequestProject.Jorgenson.ForwardOriginalSpinCoverTwoTermCore
public import RequestProject.Jorgenson.ForwardOriginalSpinCoverSpectralControlCore

/- Compatibility facade. The moved declarations are reexported from narrow
cores whose validation belongs to separate source-bound receipts. Original
imports are preserved. `spinDoubleCoverHeat_summable` and
`spinDoubleCoverSpectralControl` moved, with unchanged statements, to
`ForwardOriginalSpinCoverSpectralControlCore`; their former proofs referred
to an undefined `coverEigen` and did not compile. This module now
compiles (it contains no declarations of its own). -/

public import RequestProject.Jorgenson.ForwardSpinCoverIndexCore

public import RequestProject.Jorgenson.ForwardSpinCoverHeatDirectSum
public import RequestProject.Jorgenson.ForwardSpinEllipticHeatTwoTerm
public import RequestProject.Jorgenson.ForwardHeatZetaInterface
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Original index-two elliptic covering heat and spectral control

The full x/y/diagonal covering heat functions were defined from
the original Fourier eigenvalues. Their exact equality with scalar
plus the corresponding half-spin heat trace has already been proved
by a FULL parity/shear index equivalence and absolute Gaussian
summability, without assuming any determinant identity.

The following now supplies:
  * genuine cover-lattice Gaussian summability (all Z² modes);
  * the precise SINGLE scalar harmonic zero mode;
  * true two-term heat expansion
      H_cover(t) = 2*b/(4*pi*t) + O(t),
    with *zero constant term* and a derived error bound;
  * SpectralControl of the genuine cover eigenvalues for Mellin zeta.

The spin heat summand has no zero mode by its actual half-shift gap.
The cover's area is twice the base area, exactly accounting for the
factor of two in the t^-1 heat coefficient.

No target-valued hypothesis.
-/
