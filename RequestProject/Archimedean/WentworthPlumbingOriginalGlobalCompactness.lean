module

public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalNoncollapse
public import RequestProject.Archimedean.ComplexFibreCompact
public import RequestProject.Archimedean.ComplexFibreHausdorff
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

set_option autoImplicit false

/-!
# COMPACTNESS of the actual two-curve cut-and-sewn global plumbing fibre

The arithmetic-cohomology repo ALREADY PROVES compactness and
Hausdorffness of every genuine projective complex-fibre point
space, using its actual analytic topology and algebraic properness.

The first global Wentworth plumbing modules now construct
X_t^cut as the quotient of TWO ORIGINAL such point spaces,
after removing the coordinate OPEN disks and identifying
only their genuine balanced boundary circles z_plus*z_minus=t.

This file reuses the already proved ORIGINAL compactness,
rather than introducing an abstract compact-surface hypothesis.

1. Each ORIGINAL cut set is the complement of the image of
   a Euclidean OPEN disk under its true marked open partial
   homeomorphism inverse: this image is OPEN.
2. Each original cut set is therefore CLOSED in the already
   compact original complex-fibre point space.
3. Both original cut point subtypes are COMPACT.
4. Their disjoint sum is COMPACT.
5. The concrete quotient map of the ORIGINAL two cut curves
   is SURJECTIVE and CONTINUOUS in its final topology.
6. The actual sewn quotient X_t^cut is therefore COMPACT.

Injectivity of the component inclusions and exactness of the
physical cross-seam relation were independently proved in
WentworthPlumbingOriginalGlobalNoncollapse.

IMPORTANT: compactness DOES NOT imply Hausdorffness of the
quotient; that needs a closed seam equivalence relation or
explicit collars, and remains a distinct active mathematical
frontier. Nor does compactness construct a holomorphic atlas
or a holomorphic family over the complex t-disk.

SOURCE ONLY: no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ}

/-- The physically removed open disk is OPEN IN THE ACTUAL
original compact complex-fibre topology. This relies on
the original marked chart's open-partial-homeomorphism law
and its EXISTING closed disk inclusion, not on a new
topology or a postulated collar embedding. -/
theorem OriginalCompactExteriorCap.removedDisk_isOpen
    (cap : OriginalCompactExteriorCap σ a) :
    letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
      complexRationalPointTopology cap.C σ
    IsOpen (cap.originalChart.symm ''
      Metric.ball (0 : ℂ) (Real.exp a)) := by
  letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
    complexRationalPointTopology cap.C σ
  exact cap.originalChart.isOpen_image_symm_of_subset_target
    Metric.isOpen_ball cap.openDisk_subset_chart

/-- The ORIGINAL compact curve CUT set is CLOSED: its deleted
disk is open in the same pre-existing complex-fibre topology.
This supplies the exact compact-subspace hypothesis. -/
theorem OriginalCompactExteriorCap.cutSet_isClosed
    (cap : OriginalCompactExteriorCap σ a) :
    letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
      complexRationalPointTopology cap.C σ
    IsClosed cap.cutSet := by
  letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
    complexRationalPointTopology cap.C σ
  have hSet :
      cap.cutSet =
        (cap.originalChart.symm ''
          Metric.ball (0 : ℂ) (Real.exp a))ᶜ := by
    ext p
    exact cap.mem_cutSet_iff_not_openDisk p
  rw [hSet]
  exact cap.removedDisk_isOpen.isClosed_compl

/-- Each ACTUAL original cut compact fibre is a compact subset
of the ORIGINAL already compact analytic complex-fibre point space. -/
theorem OriginalCompactExteriorCap.cutSet_isCompact
    (cap : OriginalCompactExteriorCap σ a) :
    letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
      complexRationalPointTopology cap.C σ
    IsCompact cap.cutSet := by
  letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
    complexRationalPointTopology cap.C σ
  letI : CompactSpace (ComplexRationalPoint cap.C σ) :=
    complexRationalPoint_compactSpace cap.C σ
  exact cap.cutSet_isClosed.isCompact

/-- The precise SUBTYPE of ORIGINAL exterior points remaining
after the physical disk cut carries a compact topology. -/
theorem OriginalCompactExteriorCap.cutPoint_compactSpace
    (cap : OriginalCompactExteriorCap σ a) :
    letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
      complexRationalPointTopology cap.C σ
    CompactSpace cap.CutPoint := by
  letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
    complexRationalPointTopology cap.C σ
  exact isCompact_iff_compactSpace.mp cap.cutSet_isCompact

/-- The original cut component also retains Hausdorffness
from the separately already proved original complex-fibre
separatedness theorem. This says nothing yet about the
quotient's Hausdorffness, which needs an additional theorem. -/
theorem OriginalCompactExteriorCap.cutPoint_t2Space
    (cap : OriginalCompactExteriorCap σ a) :
    letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
      complexRationalPointTopology cap.C σ
    T2Space cap.CutPoint := by
  letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
    complexRationalPointTopology cap.C σ
  letI : T2Space (ComplexRationalPoint cap.C σ) :=
    complexRationalPoint_t2Space cap.C σ
  infer_instance

variable (pl : OriginalBalancedCutPlumbing σ a)

/-- The entire disjoint sum of BOTH ORIGINAL cut compact
complex-fibre pieces is compact before sewing. -/
theorem OriginalBalancedCutPlumbing.preglued_compactSpace :
    letI : TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
      complexRationalPointTopology pl.plus.C σ
    letI : TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
      complexRationalPointTopology pl.minus.C σ
    CompactSpace pl.Preglued := by
  letI : TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
    complexRationalPointTopology pl.plus.C σ
  letI : TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
    complexRationalPointTopology pl.minus.C σ
  letI : CompactSpace pl.plus.CutPoint :=
    pl.plus.cutPoint_compactSpace
  letI : CompactSpace pl.minus.CutPoint :=
    pl.minus.cutPoint_compactSpace
  infer_instance

/-- Every original sewn quotient point has an ACTUAL original
point representative from one of the TWO cut original curves.
Nothing outside those two original curve carriers is added. -/
theorem OriginalBalancedCutPlumbing.quotientProjection_surjective :
    Function.Surjective
      (fun p : pl.Preglued =>
        (Quot.mk pl.seamRelation p : pl.CutGlued)) := by
  intro x
  induction x using Quot.ind with
  | _ p => exact ⟨p, rfl⟩

/-- THE GLOBAL COMPACTNESS ENDPOINT for one noncentral balanced
original separating plumbing fibre:
  X_t^cut is a compact topological space.

This uses only the TWO ACTUAL already compact original curves,
their proved closed physical cuts, and the explicit continuous,
surjective quotient projection of the genuine seam matching.

Unlike an arbitrary 'compact' input hypothesis, this is derived
from the accepted original projective complex-fibre geometry. -/
theorem OriginalBalancedCutPlumbing.glued_compactSpace :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    CompactSpace pl.CutGlued := by
  letI : TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
    complexRationalPointTopology pl.plus.C σ
  letI : TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
    complexRationalPointTopology pl.minus.C σ
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  letI : CompactSpace pl.Preglued :=
    pl.preglued_compactSpace
  have hCont :
      Continuous (fun p : pl.Preglued =>
        (Quot.mk pl.seamRelation p : pl.CutGlued)) :=
    pl.continuous_quotient_projection
  exact pl.quotientProjection_surjective.compactSpace hCont

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
