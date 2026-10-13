module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskSewingNoncollapse
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskSeamRawPairSameSewing
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalNoncollapse
public import RequestProject.Archimedean.WentworthPlumbingParameterPolarSeam

set_option autoImplicit false

/-!
# COMPLETENESS OF THE TRUE ORIGINAL NONZERO CROSS-CURVE PHYSICAL SEAM PARAMETRIZATION

The previous full-disk original geometric source proved that each
coordinate triple (t,z,w) with
   |z|=|w|=sqrt(|t|), z*w=t
produces a pair of literal positive/negative raw old-curve points
identified by the SAME actual physical fullRawSewing quotient,
including at the old central marked node.

The reverse statement matters: a CLOSED set of POSSIBLE matched
points cannot prove Hausdorffness unless it is the ENTIRE
nontrivial equivalence graph. This module derives that converse
on every REAL nonzero fibre from the already proved old
`inclPlus_eq_inclMinus_iff`—the theorem saying cross-component
equality in the original fixed-t Quot is EXACTLY the old
balanced angular seam pairing.

Given original retained positive p and negative q at the SAME
nonzero original smoothing parameter t, if their physical
fullRawSewing classes agree, the previous full raw comparison
identifies this with equality of the OLD actual fixed-t
`inclPlus p = inclMinus q`. Therefore there is an actual real
angle theta with both points the ORIGINAL marked inverse-chart
seam points at theta and t.arg-theta.

Construct the complex original seam coordinates directly as
  z = circlePoint(sqrt(||t||),theta),
  w = circlePoint(sqrt(||t||),t.arg-theta).
The already proved physical balanced-circle results give
  |z|=|w|=sqrt(||t||),  z*w=t,
without discontinuous argument choice as a function of t.
Both ORIGINAL marked inverse-chart points agree LITERALLY with
p and q, so this yields a witness in the same compact full-disk
physical seam coordinate carrier of the preceding modules.

Thus on t!=0, opposite original curve raw points have equal
sewn classes IF AND ONLY IF they belong to the ACTUAL
full-disk balanced seam pair graph. The old t=0 central
cross-curve converse was already proved separately using the
old primitive original marked Quot.

SOURCE ONLY: no Lean/lake compilation, CI/Actions or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance fullCrossPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance fullCrossMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- The REAL original old nonzero positive/negative cut
classes agree in the FULL sewing if and only if they are
identified by the previously proved fixed-t physical
balanced-seam angular relation. -/
theorem OriginalFixedTwoCurvePlumbing.oldCrossRaw_eq_iff_seam
    (t : P.Parameter)
    (p : (P.fibreData t.val t.property).plus.CutPoint)
    (q : (P.fibreData t.val t.property).minus.CutPoint) :
    P.fullRawSewing (P.oldRawIntoFullRaw ⟨t,Sum.inl p⟩) =
      P.fullRawSewing (P.oldRawIntoFullRaw ⟨t,Sum.inr q⟩) ↔
      ∃ theta : ℝ,
        p = (P.fibreData t.val t.property).plus.seamPoint theta ∧
        q = (P.fibreData t.val t.property).minus.seamPoint
          (t.val.arg-theta) := by
  rw [P.fullRawSewing_old,P.fullRawSewing_old]
  have hOld :
      (Sum.inl (P.totalSewingProjection ⟨t,Sum.inl p⟩) :
         P.ExtendedPoints) =
      Sum.inl (P.totalSewingProjection ⟨t,Sum.inr q⟩) ↔
      (P.fibreData t.val t.property).inclPlus p =
        (P.fibreData t.val t.property).inclMinus q := by
    change (Sum.inl (⟨t,(P.fibreData t.val t.property).inclPlus p⟩ :
      P.TotalPoints) : P.ExtendedPoints) =
      Sum.inl (⟨t,(P.fibreData t.val t.property).inclMinus q⟩ :
      P.TotalPoints) ↔ _
    simp only [Sum.inl.injEq,Sigma.mk.inj_iff,heq_eq_eq,
      true_and]
  exact hOld.trans
    ((P.fibreData t.val t.property).inclPlus_eq_inclMinus_iff p q)

/-- The two angular coordinates of a GENUINE old fixed-t
seam pairing yield a witness in the SAME full-disk closed
complex-coordinate seam source, not an unrelated model. -/
noncomputable def OriginalFixedTwoCurvePlumbing.physicalSeamOfAngle
    (t : P.Parameter) (theta : ℝ) :
    P.FullPhysicalSeam := by
  let z := circlePoint (balancedRadius t.val) theta
  let w := circlePoint (balancedRadius t.val) (t.val.arg-theta)
  have hz : ‖z‖ = balancedRadius t.val := by
    simp only [z]
    exact circlePoint_norm _ _ (balancedRadius_nonneg _)
  have hw : ‖w‖ = balancedRadius t.val := by
    simp only [w]
    exact circlePoint_norm _ _ (balancedRadius_nonneg _)
  have hprod : z*w=t.val := by
    exact balanced_circlePoint_product_eq t.val theta
  exact ⟨(P.noncentralToFull t,(z,w)),⟨hz,hw,hprod⟩⟩

/-- The actual positive old cut point at theta is exactly
the SAME original projective curve point as the full-disk
seam raw endpoint of the corresponding (t,z,w) triple. -/
theorem OriginalFixedTwoCurvePlumbing.physicalSeamOfAngle_plus
    (t : P.Parameter) (theta : ℝ) :
    P.fullSeamPlusRaw (P.physicalSeamOfAngle t theta) =
      P.oldRawIntoFullRaw
        ⟨t,Sum.inl
          ((P.fibreData t.val t.property).plus.seamPoint theta)⟩ := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · change Sum.inl (P.plus.originalChart.symm
        (circlePoint (balancedRadius t.val) theta)) =
      Sum.inl (P.plus.originalChart.symm
        (circlePoint (Real.exp (P.logRadius t.val)) theta))
    rw [P.exp_logRadius t.val t.property]

/-- Same original old negative marked inverse-chart point,
with the TRUE physical phase t.arg-theta, and no extra
symmetry assumption between the two unrelated original curves. -/
theorem OriginalFixedTwoCurvePlumbing.physicalSeamOfAngle_minus
    (t : P.Parameter) (theta : ℝ) :
    P.fullSeamMinusRaw (P.physicalSeamOfAngle t theta) =
      P.oldRawIntoFullRaw
        ⟨t,Sum.inr ((P.fibreData t.val t.property).minus.seamPoint
            (t.val.arg-theta))⟩ := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · change Sum.inr (P.minus.originalChart.symm
        (circlePoint (balancedRadius t.val) (t.val.arg-theta))) =
      Sum.inr (P.minus.originalChart.symm
        (circlePoint (Real.exp (P.logRadius t.val)) (t.val.arg-theta)))
    rw [P.exp_logRadius t.val t.property]

/-- EXACT old nonzero original full RAW cross-component
CONVERSE: if positive p and negative q at one physical
parameter t name the SAME sewn point, there exists an
ACTUAL full-disk compact balanced seam-coordinate witness
whose raw endpoints are LITERALLY these original points. -/
theorem OriginalFixedTwoCurvePlumbing.oldCrossRaw_eq_seamWitness
    (t : P.Parameter)
    (p : (P.fibreData t.val t.property).plus.CutPoint)
    (q : (P.fibreData t.val t.property).minus.CutPoint)
    (h : P.fullRawSewing
        (P.oldRawIntoFullRaw ⟨t,Sum.inl p⟩) =
      P.fullRawSewing
        (P.oldRawIntoFullRaw ⟨t,Sum.inr q⟩)) :
    ∃ s : P.FullPhysicalSeam,
      P.oldRawIntoFullRaw ⟨t,Sum.inl p⟩ =
        P.fullSeamPlusRaw s ∧
      P.oldRawIntoFullRaw ⟨t,Sum.inr q⟩ =
        P.fullSeamMinusRaw s := by
  obtain ⟨theta,hp,hq⟩ :=
    (P.oldCrossRaw_eq_iff_seam t p q).mp h
  refine ⟨P.physicalSeamOfAngle t theta,?_,?_⟩
  · rw [hp,P.physicalSeamOfAngle_plus]
  · rw [hq,P.physicalSeamOfAngle_minus]

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
