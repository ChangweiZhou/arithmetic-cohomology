module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckContinuous
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckOpenInjective
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

set_option autoImplicit false

/-!
# FIRST ACTUAL RELATIVE TWO-DIMENSIONAL NECK OPEN EMBEDDING OF ORIGINAL FAMILY

The genuine ORIGINAL compact-curve plumbing family over the
small noncentral complex t-disk was built from ONE FIXED
pair of original projective complex curves and actual
t-dependent balanced disk cuts, with TOTAL topology induced
from their fixed ambient original complex point spaces
and the real physical seam quotient z_plus*z_minus=t.

This is not merely the disjoint union topology of fibres.

Earlier new sources independently construct:

1. For every original open joint neck coordinate subset
   W⊂ℂ², literal positive and negative marked original
   fixed-curve chart slices are OPEN in the genuine ambient
   parameter×original-curve topology.
2. Their true moving original seam saturation preserves
   membership under all original parameter-dependent
   quotient identifications, even when W varies in t.
3. The exact image of these saturated original slices is
   the image of the ALREADY constructed original
   `jointNeckPoint` map.
4. Hence that true relative neck map is OPEN into the
   real jointly varying sewn family total topology.
5. Equality of its sewn images forces equality of the
   ORIGINAL complex parameter, then equality of the
   original fibrewise neck coordinate (INJECTIVE).
6. The same genuine map is JOINTLY CONTINUOUS through
   the moving radius r(t)=sqrt(||t||), by closed-half
   pasting using original plus/minus inverse charts
   and the REAL original t/z seam equality.

We assemble these independent actual source theorems to
construct a TRUE OPEN TOPOLOGICAL EMBEDDING of the
joint complex 2-dimensional neck into the ORIGINAL sewn
family total carrier. Its image is OPEN and it has a
CONTINUOUS INVERSE onto that image.

The source is an ACTUAL open subset of ℂ², and on this
neck the original family parameter projection is
literally the FIRST holomorphic complex coordinate t.
The transition to the two marked coordinates is
(t,z)→(t,z) on the plus original core and
(t,z)→(t,t/z) on the minus original core.

What remains for a full PROPER HOLOMORPHIC family:
make the original uncut plus/minus family core charts
jointly OPEN and holomorphic in t, prove coverage and all
relative holomorphic overlaps, and build the t=0 node.

SOURCE-ONLY proof candidate; no Lean/lake compilation,
CI, new branch or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

/-- MAIN G1C-3B TOPOLOGICAL ORIGINAL RELATIVE NECK:
`jointNeckPoint` is a TRUE OPEN EMBEDDING into the
actual total-family topology, whose definition uses
the same fixed two original projective complex curves.

No abstract topological family, extra choice of collar
embedding, or assumed sewing openness is supplied. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckPoint_isOpenEmbedding :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    IsOpenEmbedding P.jointNeckPoint := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    P.jointNeckPoint_continuous
    P.jointNeckPoint_injective
    P.jointNeckPoint_isOpenMap

/-- The originally constructed relative neck map has a
GENUINE topological homeomorphism from the joint (t,z)
coordinate domain onto its ACTUAL image in the moving
compact-curve sewn family. Its continuous inverse is
derived from the proved physical open embedding. -/
noncomputable def OriginalFixedTwoCurvePlumbing.jointNeckHomeomorphRange :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    P.JointNeckCoordinate ≃ₜ
      {y : P.TotalPoints // y ∈ Set.range P.jointNeckPoint} := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  exact P.jointNeckPoint_isOpenEmbedding.isEmbedding.toHomeomorph

/-- In particular the original relative neck's INVERSE
is continuous on its actual OPEN image, including the
parameter-dependent moving physical sewing circle. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckHomeomorphRange_inverse_continuous :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    Continuous (P.jointNeckHomeomorphRange.symm) := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  exact P.jointNeckHomeomorphRange.symm.continuous

/-- The actual noncentral original physical relative neck
occupies a truly OPEN subset of the parameter-varying
sewn total space, not merely an open subset in each
separate complex curve fibre. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckRange_isOpen :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    IsOpen (Set.range P.jointNeckPoint) := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  exact P.jointNeckPoint_isOpenEmbedding.isOpen_range

/-- The map of ACTUAL original complex deformation
parameters on the relative geometric neck is LITERALLY
the first complex coordinate t, with no arbitrary
reparametrization or hidden base change. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeck_projection_eq_fst
    (tz : P.JointNeckCoordinate) :
    P.parameterProjection (P.jointNeckPoint tz) =
      tz.val.1 :=
  P.jointNeckPoint_over_parameter tz

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
