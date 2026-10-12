module

public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckContinuous
public import RequestProject.Archimedean.WentworthPlumbingOriginalClosedSeamGraph
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalHausdorff

set_option autoImplicit false

/-!
# The physical seam is an EMBEDDED CLOSED complex circle in the ORIGINAL quotient

The new global original plumbing construction now has:
- two actual cut compact complex curves;
- a compact Hausdorff quotient by ONLY reciprocal-coordinate
  physical seam identifications z_plus*z_minus=t;
- the actual balanced complex circle |z|=sqrt(||t||),
  a compact subtype of the unchanged complex coordinate plane;
- original inverse marked holomorphic chart maps on that
  compact circle.

This module proves the ACTUAL sewn surface seam is a CLOSED
EMBEDDED copy of the original complex circle, not an abstract
boundary component postulated in the global surface.

The map from the compact original circle to the quotient is
  z |-> [original_plus_chart^{-1}(z)].
It is continuous by the ORIGINAL inverse marked chart plus
the already-constructed quotient map, and is injective
because the original plus cut surface does not collapse
under the exact sewing equivalence.

Compact-domain/Hausdorff-codomain then gives a CLOSED
TOPOLOGICAL EMBEDDING, so the geometric seam has the
correct actual circle topology in the quotient.

Crucially its image is EXACTLY the intersection of the
two ORIGINAL cut-surface images, not a larger space on
which the two curves overlap spuriously. This is the
sharp global topological gluing interface.

A two-dimensional open holomorphic neck chart is still
required; a closed embedded seam circle alone does not
make the global sewn quotient a complex manifold.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance embeddedSeamPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance embeddedSeamMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ
local instance embeddedSeamGluedTopology :
    TopologicalSpace pl.CutGlued := pl.gluedTopology

/-- The ACTUAL physical balanced circle mapped into the sewn
global point carrier through the original positive complex
curve inverse chart and the primitive quotient injection. -/
def OriginalBalancedCutPlumbing.gluedSeamMap
    (z : pl.SeamCircle) : pl.CutGlued :=
  pl.inclPlus (pl.seamPlusOfCircle z)

/-- The same physical seam point is LITERALLY the negative
original compact curve point in the quotient, transported by
the original reciprocal holomorphic coordinate t/z. -/
theorem OriginalBalancedCutPlumbing.gluedSeamMap_minus
    (z : pl.SeamCircle) :
    pl.gluedSeamMap z =
      pl.inclMinus (pl.seamMinusOfCircle z) := by
  rw [OriginalBalancedCutPlumbing.gluedSeamMap,
    pl.seamPlusOfCircle_angle z,
    pl.seamMinusOfCircle_angle z]
  exact pl.inclPlus_seam_eq_inclMinus z.val.arg

/-- The seam embedding is continuous in the genuine
final topology of the ACTUAL original two-curve quotient. -/
theorem OriginalBalancedCutPlumbing.gluedSeamMap_continuous :
    Continuous pl.gluedSeamMap :=
  pl.inclPlus_continuous.comp
    pl.seamPlusOfCircle_continuous

/-- The ACTUAL original seam circle suffers no collapse
after global sewing, even at real-angle period seams;
injectivity uses original chart inverse laws and
the proved physical cross-cap equivalence structure. -/
theorem OriginalBalancedCutPlumbing.gluedSeamMap_injective :
    Function.Injective pl.gluedSeamMap := by
  intro z w hz
  have hPlus :
      pl.seamPlusOfCircle z =
        pl.seamPlusOfCircle w :=
    pl.inclPlus_injective hz
  have hCoord := congrArg
    (fun p : pl.plus.CutPoint =>
      pl.plus.originalChart p.val) hPlus
  have hzCoord :
      pl.plus.originalChart
        (pl.seamPlusOfCircle z).val = z.val :=
    pl.plus.originalChart.right_inv
      (pl.seamCircle_plus_target z)
  have hwCoord :
      pl.plus.originalChart
        (pl.seamPlusOfCircle w).val = w.val :=
    pl.plus.originalChart.right_inv
      (pl.seamCircle_plus_target w)
  rw [hzCoord,hwCoord] at hCoord
  exact Subtype.ext hCoord

/-- The original physical balanced seam is a CLOSED
TOPOLOGICAL EMBEDDING of the genuine complex sphere,
proved from already constructed compactness, Hausdorffness
and actual chart inverse/quotient injectivity. -/
theorem OriginalBalancedCutPlumbing.gluedSeamMap_isClosedEmbedding :
    IsClosedEmbedding pl.gluedSeamMap := by
  letI : CompactSpace pl.SeamCircle :=
    isCompact_iff_compactSpace.mp
      pl.seamComplexCircle_compact
  letI : T2Space pl.CutGlued :=
    pl.glued_t2Space
  exact pl.gluedSeamMap_continuous.isClosedEmbedding
    pl.gluedSeamMap_injective

/-- Image of the original physically embedded seam is
EXACTLY the overlap of the two ORIGINAL cut-curve
inclusions into the quotient. No exterior interior
points or unrelated original curve points are identified. -/
theorem OriginalBalancedCutPlumbing.gluedSeam_range_eq_inter :
    Set.range pl.gluedSeamMap =
      Set.range pl.inclPlus ∩ Set.range pl.inclMinus := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    constructor
    · exact ⟨pl.seamPlusOfCircle z,rfl⟩
    · exact ⟨pl.seamMinusOfCircle z,
        pl.gluedSeamMap_minus z⟩
  · rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
    have heq : pl.inclPlus p = pl.inclMinus q :=
      hp.trans hq.symm
    obtain ⟨theta,hP,hQ⟩ :=
      (pl.inclPlus_eq_inclMinus_iff p q).mp heq
    let z : pl.SeamCircle :=
      ⟨circlePoint (Real.exp a) theta,
        circlePoint_norm _ _ (Real.exp_pos _).le⟩
    refine ⟨z, ?_⟩
    rw [← hp]
    change pl.inclPlus (pl.seamPlusOfCircle z) =
      pl.inclPlus p
    apply congrArg pl.inclPlus
    have hz : pl.seamPlusOfCircle z =
        pl.plus.seamPoint theta := by
      apply Subtype.ext
      rfl
    rw [hz]
    exact hP.symm

/-- The physically embedded balanced circle is a CLOSED
subset of the actual topologically sewn compact quotient. -/
theorem OriginalBalancedCutPlumbing.gluedSeam_range_closed :
    IsClosed (Set.range pl.gluedSeamMap) :=
  pl.gluedSeamMap_isClosedEmbedding.isClosed_range

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
