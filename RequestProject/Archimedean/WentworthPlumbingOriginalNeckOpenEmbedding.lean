module

public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckImageEquivalence
public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckOpenSaturation
public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckAnalyticOverlap
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

set_option autoImplicit false

/-!
# THE ORIGINAL WENTWORTH PLUMBING NECK IS AN OPEN EMBEDDING

This is the missing critical G1C-2 topological neck theorem.

The map here is NOT an arbitrarily chosen chart into an
abstract geometric collar: it is the old already constructed
actual piecewise ORIGINAL curve inverse-chart map
  neckPoint : NeckCoordinate -> CutGlued,
with the original positive cut on radius |z|>=sqrt(|t|)
and original negative cut on radius |z|<sqrt(|t|),
identified by the real physical equation z_plus*z_minus=t.

Earlier ORIGINAL geometry sources established:
1. its domain is an OPEN subset of complex coordinates;
2. it is continuous by two closed-half original chart
   maps and their equality on the balanced seam;
3. it is injective by the exactly generated original
   seam relation and the radial cross-side contradiction;
4. for every OPEN W in ℂ contained in the genuine common
   original chart domain, the preglued plus/minus cut
   slices are open, are saturated under the original
   holomorphic seam, and their quotient image is open;
5. that quotient image equals the image of neckPoint
   on the exact original coordinate set W.

We now discharge the LAST topological condition: neckPoint
is an OPEN MAP from the genuine original neck coordinate
space to the ACTUAL cut-and-sewn quotient. Therefore it is
an OPEN TOPOLOGICAL EMBEDDING with OPEN IMAGE and the inverse
on its image is CONTINUOUS.

No invariance-of-domain axiom, abstract analytic atlas, or
artificially assumed neck inverse is introduced.

This source does NOT yet give all original complement core
holomorphic charts or a jointly holomorphic total family.
Those are the next exact mathematical gaps after G1C-2's
neck embedding.

SOURCE ONLY, no Lean/lake compilation, CI, or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance neckOpenPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance neckOpenMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ

/-- ANY open subset of the ORIGINAL domain of the constructed
neckPoint map is the preimage of an honest open complex set,
intersected with the true original two-chart target overlap.
This uses the subtype's actual induced complex topology,
not a separately chosen boundary topology. -/
theorem OriginalBalancedCutPlumbing.neckOpen_has_complex_representation
    (U : Set pl.NeckCoordinate) (hU : IsOpen U) :
    ∃ W : Set ℂ,
      IsOpen W ∧ W ⊆ pl.neckCoordinateSet ∧
      U = {z : pl.NeckCoordinate | z.val ∈ W} := by
  obtain ⟨V,hV,hEq⟩ := (isOpen_induced_iff).mp hU
  let W : Set ℂ := V ∩ pl.neckCoordinateSet
  have hW : IsOpen W :=
    hV.inter pl.neckCoordinateSet_isOpen
  have hSub : W ⊆ pl.neckCoordinateSet :=
    Set.inter_subset_right
  refine ⟨W,hW,hSub,?_⟩
  ext z
  constructor
  · intro hz
    have hVmem : z.val ∈ V := by
      have hz' : z ∈ (Subtype.val ⁻¹' V : Set pl.NeckCoordinate) := by
        rw [hEq]
        exact hz
      exact hz'
    exact ⟨hVmem,z.property⟩
  · intro hz
    have hZ : z ∈
        (Subtype.val ⁻¹' V : Set pl.NeckCoordinate) :=
      hz.1
    rwa [hEq] at hZ

/-- MAIN OPEN IMAGE THEOREM: the constructed original
neckPoint is an OPEN MAP to the TRUE sewn original
cut-curve quotient.

Proof uses the original chart-slice saturation and the
image equality, not a free open-mapping theorem on
complex surfaces (the target manifold is still to be built). -/
theorem OriginalBalancedCutPlumbing.neckPoint_isOpenMap :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    IsOpenMap pl.neckPoint := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  intro U hU
  obtain ⟨W,hW,hSub,hEq⟩ :=
    pl.neckOpen_has_complex_representation U hU
  rw [hEq,
    pl.neckPoint_image_eq_quotient_slices W hSub]
  exact pl.neckSlice_quotient_image_isOpen W hW

/-- The original physical neckPoint is an ACTUAL OPEN
TOPOLOGICAL EMBEDDING into the actual global topological
cut-and-sewn compact curve quotient.

Unlike a mere continuous injection, this theorem includes
the continuous inverse on its open image as a consequence
of explicitly proved openness. -/
theorem OriginalBalancedCutPlumbing.neckPoint_isOpenEmbedding :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    IsOpenEmbedding pl.neckPoint := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    pl.neckPoint_continuous
    pl.neckPoint_injective
    pl.neckPoint_isOpenMap

/-- The genuine complex-coordinate neck occupies an OPEN
subset of the globally sewn ORIGINAL curve quotient.
The entire balanced physical seam sits in this same open
neck; it is not an isolated boundary stratum. -/
theorem OriginalBalancedCutPlumbing.neckPoint_range_isOpen :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    IsOpen (Set.range pl.neckPoint) := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  exact pl.neckPoint_isOpenEmbedding.isOpen_range

/-- The exact ORIGINAL neck coordinate map is a homeomorphism
onto its OPEN image in the global cut-and-sewn original-curve
quotient, obtained directly from its proved open embedding.

The inverse is the actual inverse of the previously constructed
original two-sided neckPoint, not a newly chosen chart map. -/
noncomputable def OriginalBalancedCutPlumbing.neckPoint_homeomorph_range :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    pl.NeckCoordinate ≃ₜ
      {y : pl.CutGlued // y ∈ Set.range pl.neckPoint} := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  exact pl.neckPoint_isOpenEmbedding.isEmbedding.toHomeomorph

/-- The inverse of the actual ORIGINAL sewn neck map is
continuous in the unchanged induced topology on its open
range, with no separately postulated inverse continuity. -/
theorem OriginalBalancedCutPlumbing.neckPoint_inverse_continuous :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    Continuous (pl.neckPoint_homeomorph_range.symm) := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  exact pl.neckPoint_homeomorph_range.symm.continuous

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
