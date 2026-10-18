module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawClosedCompact
public import RequestProject.Archimedean.WentworthPlumbingOriginalMovingCutClosed
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralMarkedNodeTopology

set_option autoImplicit false

/-!
# EXACT FIBRES OF THE CLOSED FULL-DISK RAW ORIGINAL CUT FAMILY

The full-disk original raw carrier was constructed as a CLOSED
subset of ONE fixed complex parameter disk times the sum of
the TWO unchanged original compact projective complex curves.

A compact closed carrier alone does not establish that its
fibres are the intended ORIGINAL plumbing fibres. We prove
this directly from the SAME old marked chart and physical
balanced radius r(t)=sqrt(|t|):

At any NONZERO old admissible t, a point of the full raw
family on the positive/negative original curve is allowed
IFF it is in that curve's ACTUAL earlier `cutSet` used by
the physical original cut-and-sewn construction. Thus the
raw source contains exactly the original retained old
compact-curve points (including true moving seam circles).

At the central parameter t=0, the balanced radius is ZERO.
No marked chart point is deleted, since its complex norm
cannot be strictly negative. Therefore the central raw
fibre contains EVERY point of BOTH unchanged FULL old
projective compact curves, not the two smaller exterior
caps nor an invented abstract central annulus.

These exact membership theorems form the genuine set-level
interface for a single `FullRawPoints → ExtendedPoints`
physical sewing map, which can then be checked jointly
continuous in the CORRECTED t=0 family topology.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance fullRawEqPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance fullRawEqMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- Exact positive fixed-ambient allowed-cut criterion in the
ONE original FULL t-disk, for all complex t including zero. -/
theorem OriginalFixedTwoCurvePlumbing.fullAllowed_plus_iff
    (t : P.FullParameter)
    (p : ComplexRationalPoint P.plus.C σ) :
    (t,Sum.inl p) ∈ P.fullAllowedFixed ↔
      ¬ (p ∈ P.plus.originalChart.source ∧
        ‖P.plus.originalChart p‖ < balancedRadius t.val) := by
  simp [OriginalFixedTwoCurvePlumbing.fullAllowedFixed,
    OriginalFixedTwoCurvePlumbing.fullDeletedFixed,
    OriginalFixedTwoCurvePlumbing.fullPlusDeleted,
    OriginalFixedTwoCurvePlumbing.fullMinusDeleted,
    OriginalFixedTwoCurvePlumbing.fullAmbientPlus,
    OriginalFixedTwoCurvePlumbing.fullAmbientMinus]

/-- Exact original negative fixed-ambient allowed-cut
criterion over the SAME unpunctured smoothing parameter. -/
theorem OriginalFixedTwoCurvePlumbing.fullAllowed_minus_iff
    (t : P.FullParameter)
    (q : ComplexRationalPoint P.minus.C σ) :
    (t,Sum.inr q) ∈ P.fullAllowedFixed ↔
      ¬ (q ∈ P.minus.originalChart.source ∧
        ‖P.minus.originalChart q‖ < balancedRadius t.val) := by
  simp [OriginalFixedTwoCurvePlumbing.fullAllowedFixed,
    OriginalFixedTwoCurvePlumbing.fullDeletedFixed,
    OriginalFixedTwoCurvePlumbing.fullPlusDeleted,
    OriginalFixedTwoCurvePlumbing.fullMinusDeleted,
    OriginalFixedTwoCurvePlumbing.fullAmbientPlus,
    OriginalFixedTwoCurvePlumbing.fullAmbientMinus]

/-- The ORIGINAL positive cut point at nonzero parameter
is allowed in the new full-disk raw family IFF it belongs
to the actual old physical cutSet of the SAME fixed curve. -/
theorem OriginalFixedTwoCurvePlumbing.fullAllowed_plus_iff_oldCut
    (t : P.Parameter)
    (p : ComplexRationalPoint P.plus.C σ) :
    (P.noncentralToFull t,Sum.inl p) ∈
        P.fullAllowedFixed ↔
      p ∈ (P.fibreData t.val t.property).plus.cutSet := by
  rw [P.fullAllowed_plus_iff]
  have hOld := P.plusCut_iff_not_movingDeleted t p
  exact hOld.symm

/-- The corresponding negative original physical moving-cap
cutSet is EXACTLY the negative part of the new full raw carrier. -/
theorem OriginalFixedTwoCurvePlumbing.fullAllowed_minus_iff_oldCut
    (t : P.Parameter)
    (q : ComplexRationalPoint P.minus.C σ) :
    (P.noncentralToFull t,Sum.inr q) ∈
        P.fullAllowedFixed ↔
      q ∈ (P.fibreData t.val t.property).minus.cutSet := by
  rw [P.fullAllowed_minus_iff]
  exact (P.minusCut_iff_not_movingDeleted t q).symm

/-- At ACTUAL complex smoothing parameter zero, the raw
positive fibre retains EVERY old smooth projective
compact complex-fibre curve point. There is NO balanced
radius deletion left at the original marked center. -/
theorem OriginalFixedTwoCurvePlumbing.fullAllowed_centralPlus
    (p : ComplexRationalPoint P.plus.C σ) :
    (P.fullZero,Sum.inl p) ∈ P.fullAllowedFixed := by
  rw [P.fullAllowed_plus_iff]
  change ¬ (p ∈ P.plus.originalChart.source ∧
    ‖P.plus.originalChart p‖ < Real.sqrt ‖(0 : ℂ)‖)
  simp only [norm_zero, Real.sqrt_zero]
  intro h
  exact (not_lt_of_ge (norm_nonneg _)) h.2

/-- At parameter t=0 the negative FULL original compact
projective curve likewise survives with ALL its points. -/
theorem OriginalFixedTwoCurvePlumbing.fullAllowed_centralMinus
    (q : ComplexRationalPoint P.minus.C σ) :
    (P.fullZero,Sum.inr q) ∈ P.fullAllowedFixed := by
  rw [P.fullAllowed_minus_iff]
  change ¬ (q ∈ P.minus.originalChart.source ∧
    ‖P.minus.originalChart q‖ < Real.sqrt ‖(0 : ℂ)‖)
  simp only [norm_zero, Real.sqrt_zero]
  intro h
  exact (not_lt_of_ge (norm_nonneg _)) h.2

/-- The central fibre of the ONE original full raw
closed family is EXACTLY the entire unchanged disjoint
sum of its two original old projective compact curves. -/
theorem OriginalFixedTwoCurvePlumbing.fullRaw_centralRange :
    {x : P.FullRawAmbient | x.1 = P.fullZero} ∩
      P.fullAllowedFixed =
    {x : P.FullRawAmbient | x.1 = P.fullZero} := by
  ext ⟨t,x⟩
  constructor
  · exact And.left
  · intro ht
    constructor
    · exact ht
    · cases x with
      | inl p =>
        subst t
        exact P.fullAllowed_centralPlus p
      | inr q =>
        subst t
        exact P.fullAllowed_centralMinus q

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
