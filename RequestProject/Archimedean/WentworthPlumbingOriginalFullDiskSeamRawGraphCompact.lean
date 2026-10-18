module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskSeamCoordinatesCompact
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawFibreComparison
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralAxesMarkedAttachment
public import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false

/-!
# COMPACT ORIGINAL TWO-CURVE SEAM PAIR GRAPH IN THE ACTUAL FULL RAW SPACE

The previous source constructs the entire genuine physical seam
coordinate carrier in the UNPUNCTURED complex parameter disk:
  |z| = |w| = sqrt(|t|), z*w = t.
It is closed and compact over EVERY compact subset of the
original full complex base, including t=0.

This module maps that geometric seam coordinate space to the
SAME original RAW two-curve family, using the previously selected
holomorphic marked inverse charts of the TWO unchanged original
smooth projective compact curves:

  plusRaw(t,z,w)  = (t, plusOriginalChart.symm z),
  minusRaw(t,z,w) = (t, minusOriginalChart.symm w).

The seam equations give the true coordinate bounds |z|,|w|≤R0,
so both original inverse charts are defined and have their
original marked-chart inverse laws. Their points survive
the actual moving cut because their norm is EQUAL to, rather
than smaller than, the physical balanced cut radius.

Both seam endpoint maps are jointly CONTINUOUS in the same
actual original fixed parameter×curve product topology.
At t=0, the seam norm conditions force z=w=0, and the
two real original raw points become exactly the same TWO
marked centers used by the separately constructed central Quot.

The ordered pair map is continuous, so its image over any
compact base subset is COMPACT in the actual original
`FullRawPoints × FullRawPoints` product and hence CLOSED,
since the original raw total space embeds in a Hausdorff
fixed complex parameter × sum of original projective curves.

This produces both orientations of the WHOLE global physical
cross-curve seam graph, without a discontinuous argument branch,
an imaginary abstract family, or a free closed-relation assumption.

Proving these are EXACTLY the two non-diagonal fibres of the
actual `fullRawSewing` equivalence (not merely included
in the graph) is an independent subsequent theorem. The
corrected sewn target's Hausdorffness still also requires
the raw-to-target quotient-topology comparison.

SOURCE ONLY. No Lean/lake compilation, CI/Actions, axiom audit,
or new branch.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance seamFullPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance seamFullMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance seamFullRawTopology :
    TopologicalSpace P.FullRawPoints := P.fullRawTopology

/-- Every actual true original balanced seam positive
coordinate lies in the unchanged original PLUS marked chart
target, including the central coordinate z=0. -/
theorem OriginalFixedTwoCurvePlumbing.fullPhysicalSeam_plus_target
    (s : P.FullPhysicalSeam) :
    s.val.2.1 ∈ P.plus.originalChart.target := by
  apply P.plus.hA
  change ‖s.val.2.1‖ ≤ Real.exp a0
  exact (P.fullPhysicalSeam_bounded s.val s.property).1

/-- Same for the old independently marked original negative
compact projective curve's actual chart and seam coordinate w. -/
theorem OriginalFixedTwoCurvePlumbing.fullPhysicalSeam_minus_target
    (s : P.FullPhysicalSeam) :
    s.val.2.2 ∈ P.minus.originalChart.target := by
  apply P.minus.hA
  change ‖s.val.2.2‖ ≤ Real.exp a0
  exact (P.fullPhysicalSeam_bounded s.val s.property).2

/-- The original marked positive seam point is actually
RETAINED in the true physical full-disk moving cut: its
coordinate modulus EQUALS the balanced cut radius. -/
theorem OriginalFixedTwoCurvePlumbing.fullPhysicalSeam_plus_allowed
    (s : P.FullPhysicalSeam) :
    (s.val.1,Sum.inl
      (P.plus.originalChart.symm s.val.2.1)) ∈
        P.fullAllowedFixed := by
  rw [P.fullAllowed_plus_iff]
  intro hDeleted
  have hzTarget := P.fullPhysicalSeam_plus_target s
  rw [P.plus.originalChart.right_inv hzTarget] at hDeleted
  have heq : ‖s.val.2.1‖ = balancedRadius s.val.1.val :=
    s.property.1
  exact (lt_irrefl _) (heq ▸ hDeleted.2)

/-- Same boundary-retaining original physical moving-cut
condition on the negative original complex projective curve. -/
theorem OriginalFixedTwoCurvePlumbing.fullPhysicalSeam_minus_allowed
    (s : P.FullPhysicalSeam) :
    (s.val.1,Sum.inr
      (P.minus.originalChart.symm s.val.2.2)) ∈
        P.fullAllowedFixed := by
  rw [P.fullAllowed_minus_iff]
  intro hDeleted
  have hwTarget := P.fullPhysicalSeam_minus_target s
  rw [P.minus.originalChart.right_inv hwTarget] at hDeleted
  have heq : ‖s.val.2.2‖ = balancedRadius s.val.1.val :=
    s.property.2.1
  exact (lt_irrefl _) (heq ▸ hDeleted.2)

/-- TRUE positive endpoint of a complete physical sewing
seam pair as a point of ONE full moving-cut raw space. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fullSeamPlusRaw
    (s : P.FullPhysicalSeam) : P.FullRawPoints :=
  ⟨(s.val.1,Sum.inl (P.plus.originalChart.symm s.val.2.1)),
    P.fullPhysicalSeam_plus_allowed s⟩

/-- TRUE independent negative endpoint at the SAME original
parameter, with its original minus marked-chart inverse. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fullSeamMinusRaw
    (s : P.FullPhysicalSeam) : P.FullRawPoints :=
  ⟨(s.val.1,Sum.inr (P.minus.originalChart.symm s.val.2.2)),
    P.fullPhysicalSeam_minus_allowed s⟩

/-- The two actual old marked seam-endpoint functions are
jointly continuous as maps of the COMPLETE physical coordinate
seam source, in the same fixed original projective-curve
RAW topology and the same original complex t. -/
theorem OriginalFixedTwoCurvePlumbing.fullSeamPlusRaw_continuous :
    Continuous P.fullSeamPlusRaw := by
  have hT : Continuous (fun s : P.FullPhysicalSeam => s.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hZ : Continuous (fun s : P.FullPhysicalSeam => s.val.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have hP : Continuous
      (fun s : P.FullPhysicalSeam =>
        P.plus.originalChart.symm s.val.2.1) :=
    P.plus.originalChart.symm.continuousOn.comp_continuous hZ
      (fun s => P.fullPhysicalSeam_plus_target s)
  apply continuous_subtype_mk
  exact hT.prodMk (continuous_inl.comp hP)

theorem OriginalFixedTwoCurvePlumbing.fullSeamMinusRaw_continuous :
    Continuous P.fullSeamMinusRaw := by
  have hT : Continuous (fun s : P.FullPhysicalSeam => s.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hW : Continuous (fun s : P.FullPhysicalSeam => s.val.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hQ : Continuous
      (fun s : P.FullPhysicalSeam =>
        P.minus.originalChart.symm s.val.2.2) :=
    P.minus.originalChart.symm.continuousOn.comp_continuous hW
      (fun s => P.fullPhysicalSeam_minus_target s)
  apply continuous_subtype_mk
  exact hT.prodMk (continuous_inr.comp hQ)

/-- Actual complete original seam pair, not an independently
declared relation on an unrelated abstract smoothing space. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fullSeamRawPair
    (s : P.FullPhysicalSeam) :
    P.FullRawPoints × P.FullRawPoints :=
  (P.fullSeamPlusRaw s,P.fullSeamMinusRaw s)

theorem OriginalFixedTwoCurvePlumbing.fullSeamRawPair_continuous :
    Continuous P.fullSeamRawPair :=
  P.fullSeamPlusRaw_continuous.prodMk
    P.fullSeamMinusRaw_continuous

/-- The full original physical seam pair has LITERALLY the
same actual complex t at both endpoints, including t=0. -/
theorem OriginalFixedTwoCurvePlumbing.fullSeamRawPair_same_parameter
    (s : P.FullPhysicalSeam) :
    P.fullRawParameter (P.fullSeamPlusRaw s) =
      P.fullRawParameter (P.fullSeamMinusRaw s) := rfl

/-- At t=0, the physical seam endpoints are exactly
the two ORIGINAL marked centers, and NO other old points. -/
theorem OriginalFixedTwoCurvePlumbing.fullSeamRawPair_at_zero
    (s : P.FullPhysicalSeam) (ht : s.val.1.val = 0) :
    P.fullSeamPlusRaw s =
      P.centralPlusIntoFullRaw P.plus.j.center ∧
    P.fullSeamMinusRaw s =
      P.centralMinusIntoFullRaw P.minus.j.center := by
  obtain ⟨hz,hw⟩ := P.fullPhysicalSeam_zero_iff s.val s.property ht
  constructor
  · apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext ht
    · change Sum.inl (P.plus.originalChart.symm s.val.2.1) =
        Sum.inl P.plus.j.center
      rw [hz,P.originalPlusMarked_symm_zero]
  · apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext ht
    · change Sum.inr (P.minus.originalChart.symm s.val.2.2) =
        Sum.inr P.minus.j.center
      rw [hw,P.originalMinusMarked_symm_zero]

/-- Positive-oriented complete original physical seam graph
over a specified compact subset D of the FULL parameter disk. -/
def OriginalFixedTwoCurvePlumbing.fullSeamRawGraphOver
    (D : Set P.FullParameter) :
    Set (P.FullRawPoints × P.FullRawPoints) :=
  P.fullSeamRawPair ''
    {s : P.FullPhysicalSeam | s.val.1 ∈ D}

/-- The seam coordinate subtype over D is COMPACT by the
previous original fixed-radius compact-coordinate theorem,
since it is a CLOSED-subtype preimage of the exact compact
original seam parameter set over D. -/
theorem OriginalFixedTwoCurvePlumbing.fullSeamCoordinateSubtype_compact
    (D : Set P.FullParameter) (hD : IsCompact D) :
    IsCompact {s : P.FullPhysicalSeam | s.val.1 ∈ D} := by
  have hClosed : IsClosed P.fullPhysicalSeamCoordinates :=
    P.fullPhysicalSeamCoordinates_isClosed
  have hBase : IsCompact (P.fullPhysicalSeamOver D) :=
    P.fullPhysicalSeamOver_compact D hD
  have hLift :
      IsCompact ((Subtype.val : P.FullPhysicalSeam →
        P.FullParameter × (ℂ × ℂ)) ⁻¹'
          P.fullPhysicalSeamOver D) :=
    hClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hBase
  convert hLift using 1
  ext s
  simp only [OriginalFixedTwoCurvePlumbing.fullPhysicalSeamOver,
    Set.mem_preimage,Set.mem_setOf_eq]
  exact and_iff_left s.property

/-- The actual ORIGINAL complete physical seam graph over ANY
compact base D is COMPACT inside the same original RAW product,
including the collapsing pair of marked centers at t=0. -/
theorem OriginalFixedTwoCurvePlumbing.fullSeamRawGraphOver_compact
    (D : Set P.FullParameter) (hD : IsCompact D) :
    IsCompact (P.fullSeamRawGraphOver D) :=
  (P.fullSeamCoordinateSubtype_compact D hD).image
    P.fullSeamRawPair_continuous

/-- Since the original fixed projective complex curve raw
carrier is Hausdorff, its true physical seam pair graph
over a compact base is not merely compact but CLOSED.
The two orientations will be unioned with the diagonal
after identifying the exact source sewing equivalence. -/
theorem OriginalFixedTwoCurvePlumbing.fullSeamRawGraphOver_isClosed
    (D : Set P.FullParameter) (hD : IsCompact D) :
    IsClosed (P.fullSeamRawGraphOver D) := by
  letI : T2Space (ComplexRationalPoint P.plus.C σ) :=
    complexRationalPoint_t2Space P.plus.C σ
  letI : T2Space (ComplexRationalPoint P.minus.C σ) :=
    complexRationalPoint_t2Space P.minus.C σ
  letI : T2Space P.FullRawPoints := inferInstance
  exact (P.fullSeamRawGraphOver_compact D hD).isClosed

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
