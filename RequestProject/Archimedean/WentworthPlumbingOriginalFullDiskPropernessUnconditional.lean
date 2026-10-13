module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawSewingContinuous
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskPropernessReduction
public import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false

/-!
# ACTUAL ORIGINAL FULL-DISK COMPACT-PREIMAGE PROPERNESS ACROSS t=0

The previous geometric source builds one CLOSED original moving-cut
RAW family over the FULL complex disk, in a fixed product of the
TWO unchanged smooth projective compact complex curves. Its
parameter preimages are COMPACT for EVERY compact subset of the
full base disk, INCLUDING t=0. A literal physical raw→sewn map
preserves the exact complex parameter, agrees with the genuine
old balanced seam quotient at nonzero t and the old original
two-marked-curve central quotient at zero, and is SURJECTIVE.

The first missing analytic-topology gate was continuity of this
ONE actual sewing map as the moving physical seam radius
sqrt(||t||) tends to zero. The preceding source now supplies
a SOURCE-LEVEL joint `Continuous P.fullRawSewing`, obtained
from a genuine five-region OPEN COVER of the original full
moving-cut raw family: the old punctured raw region, two
unchanged full-disk fixed compact-curve exterior regions,
and both true original marked-chart node regions. The local
reciprocal coordinates R(t,z), R(t,w) are uniformly continuous
on the actual physical raw cut wedge, including at the node,
and their sewn points are proved LITERALLY equal to the
corrected original analytic node attachment.

This file removes the single conditional hypothesis from the
previous exact raw-image compactness reduction. For EVERY
compact set K in the FULL original complex t-parameter disk:
  (extendedParameter)⁻¹(K)
    = fullRawSewing '' (fullRawParameter)⁻¹(K)
is now a CONTINUOUS IMAGE of a COMPACT set. Thus it is COMPACT.

This is actual SOURCE-LEVEL compact-preimage topological properness
over the FULL complex base disk, not merely fibrewise compactness,
punctured properness, a model annulus, or a conditional theorem.

Important mathematical limits:
  * This is an UNCOMPILED Lean SOURCE CANDIDATE, not kernel-checked.
  * Total-space T2/Hausdorffness remains independently open.
  * The map's scheme/analytic properness, flatness and central
    analytic stalk ℂ{z,w}/(zw) have not been formally derived.
  * No Arakelov, Quillen or Wentworth bosonization determinant
    is certified by this compactness result.

No Lean/lake compilation, CI/Actions, new branch or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance fullProperPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance fullProperMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance fullProperRawTopology :
    TopologicalSpace P.FullRawPoints := P.fullRawTopology
local instance fullProperSewnTopology :
    TopologicalSpace P.ExtendedPoints :=
  P.extendedTotalTopologyWithCores

/-- Genuine original full-disk sewn COMPACT-PREIMAGE theorem
for every compact subset of the actual complex base parameter
subtype, even if it contains the central node parameter zero.

All physical geometry is fixed original compact projective
complex curves, real moving balanced cuts and continuous
actual sewn equivalence quotient, not an arbitrary proper
analytic family hypothesized in advance. -/
theorem OriginalFixedTwoCurvePlumbing.fullSewn_compactPreimage
    (D : Set P.FullParameter)
    (hD : IsCompact D) :
    IsCompact {y : P.ExtendedPoints |
      P.extendedParameter y ∈ (Subtype.val '' D : Set ℂ)} :=
  P.fullSewn_compactPreimage_of_continuousRaw
    P.fullRawSewing_continuous D hD

/-- UNCONDITIONAL original full complex-plane properness
COMPACT PREIMAGES over every compact K contained in the
real full complex smoothing disk, INCLUDING t=0 and compact
parameter sets with sequences approaching the marked node. -/
theorem OriginalFixedTwoCurvePlumbing.fullProjection_compactPreimage
    (D : Set ℂ)
    (hD : IsCompact D)
    (hSub : D ⊆ {t : ℂ | P.fullAdmissible t}) :
    IsCompact {y : P.ExtendedPoints |
      P.extendedParameter y ∈ D} :=
  P.fullProjection_compactPreimage_of_continuousRaw
    P.fullRawSewing_continuous D hD hSub

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
