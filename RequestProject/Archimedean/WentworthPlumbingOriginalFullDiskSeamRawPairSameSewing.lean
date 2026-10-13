module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskSeamRawGraphCompact
public import RequestProject.Archimedean.WentworthPlumbingOriginalClosedSeamGraph
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawSewing

set_option autoImplicit false

/-!
# EACH FULL-DISK ORIGINAL BALANCED SEAM PAIR IS THE SAME PHYSICAL SEWN POINT

The preceding source constructed the compact original full-disk
balanced seam coordinate space:
  |z| = |w| = sqrt(|t|), z*w=t.
It maps continuously into the SAME original full moving-cut raw
carrier as the ordered pair of plus/minus old projective curve
marked inverse-chart points; its graph is compact and CLOSED
over any compact parameter set, including t=0.

Here we prove that every such geometric ordered pair belongs
to the ACTUAL physical full-disk sewing equivalence, not an
invented analogy between original curve models.

At zero, both coordinates vanish. The two raw endpoints are
EXACTLY the actual old original marked centers, which agree
in the primitive original central Quot under the earlier
`central_marked_equal` theorem.

At nonzero t, the plus complex coordinate z lies on the
same REAL original fixed-t physical seam circle
`pl.SeamCircle`, where `pl=P.fibreData t` is the unchanged
two-projective-curve physical balanced cut. The old negative
coordinate w is LITERALLY t/z because z*w=t and z≠0.
Consequently the two raw endpoints are EXACTLY the
previous original `pl.seamPlusOfCircle z` and
`pl.seamMinusOfCircle z` cut points. The old real
`mem_crossCapSeamGraph_iff` theorem identifies them
with the ACTUAL angular generator of the primitive
Quot, without using a discontinuous t.arg parameter
in the full-disk seam parametrization. `Quot.sound`
therefore gives the SAME real original sewn point.

This proves the forward inclusion of the source-level compact
cross-component physical seam graph into the kernel of the
already constructed literal original `fullRawSewing`.
The CONVERSE—every distinct cross-component sewing equality
is represented by this balanced full-disk seam coordinate
space—remains the next geometric leaf, along with the
global quotient-topology and Hausdorff comparison.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance fullPairPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance fullPairMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- The two independent complex seam coordinates satisfy
the true nonzero-t reciprocal identity w=t/z, with its
denominator nonzero forced by the original balanced radius. -/
theorem OriginalFixedTwoCurvePlumbing.fullPhysicalSeam_reciprocal
    (s : P.FullPhysicalSeam) (ht : s.val.1.val ≠ 0) :
    s.val.2.1 ≠ 0 ∧
      s.val.2.2 = s.val.1.val / s.val.2.1 := by
  have hr : 0 < balancedRadius s.val.1.val :=
    balancedRadius_pos s.val.1.val ht
  have hz : s.val.2.1 ≠ 0 :=
    norm_pos_iff.mp (s.property.1.symm ▸ hr)
  refine ⟨hz,?_⟩
  calc
    s.val.2.2 =
        (s.val.2.1 * s.val.2.2) / s.val.2.1 := by
          rw [mul_comm]
          exact (mul_div_cancel_left₀ _ hz).symm
    _ = s.val.1.val / s.val.2.1 := by
          rw [s.property.2.2]

/-- The full seam plus RAW point at nonzero t is literally
the previously constructed original fixed-t positive
balanced-circle raw representative, with the SAME old curve point. -/
theorem OriginalFixedTwoCurvePlumbing.fullSeamPlus_eq_oldSeam
    (s : P.FullPhysicalSeam) (ht : s.val.1.val ≠ 0) :
    ∃ (u : P.Parameter) (z : (P.fibreData u.val u.property).SeamCircle),
      P.fullSeamPlusRaw s =
        P.oldRawIntoFullRaw
          ⟨u,Sum.inl
            ((P.fibreData u.val u.property).seamPlusOfCircle z)⟩ ∧
      P.fullSeamMinusRaw s =
        P.oldRawIntoFullRaw
          ⟨u,Sum.inr
            ((P.fibreData u.val u.property).seamMinusOfCircle z)⟩ := by
  let u : P.Parameter :=
    ⟨s.val.1.val,⟨ht,s.val.1.property⟩⟩
  let pl := P.fibreData u.val u.property
  have hr : ‖s.val.2.1‖ = Real.exp (P.logRadius u.val) := by
    rw [P.exp_logRadius u.val u.property]
    exact s.property.1
  let z : pl.SeamCircle := ⟨s.val.2.1,hr⟩
  refine ⟨u,z,?_,?_⟩
  · apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · change Sum.inl (P.plus.originalChart.symm s.val.2.1) =
        Sum.inl (P.plus.originalChart.symm z.val)
      rfl
  · apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · change Sum.inr (P.minus.originalChart.symm s.val.2.2) =
        Sum.inr (P.minus.originalChart.symm (u.val/z.val))
      rw [(P.fullPhysicalSeam_reciprocal s ht).2]

/-- On the REAL old t!=0 original compact-curve physical
balanced boundary, the pair from the full seam coordinate
space lies in the existing original primitive sewing kernel.
This invokes the ALREADY established old real closed-equivalence
source and its genuine compact original complex seam circle. -/
theorem OriginalFixedTwoCurvePlumbing.fullSeamRawPair_sameSewn_nonzero
    (s : P.FullPhysicalSeam) (ht : s.val.1.val ≠ 0) :
    P.fullRawSewing (P.fullSeamPlusRaw s) =
      P.fullRawSewing (P.fullSeamMinusRaw s) := by
  obtain ⟨u,z,hp,hq⟩ := P.fullSeamPlus_eq_oldSeam s ht
  let pl := P.fibreData u.val u.property
  have hSeam :
      (pl.seamPlusOfCircle z,pl.seamMinusOfCircle z) ∈
        pl.crossCapSeamGraph := ⟨z,rfl⟩
  obtain ⟨theta,hPlus,hMinus⟩ :=
    (pl.mem_crossCapSeamGraph_iff _ _).mp hSeam
  have hRel : pl.seamRelation
      (Sum.inl (pl.seamPlusOfCircle z))
      (Sum.inr (pl.seamMinusOfCircle z)) :=
    ⟨theta,hPlus,hMinus⟩
  have hEq : pl.inclPlus (pl.seamPlusOfCircle z) =
      pl.inclMinus (pl.seamMinusOfCircle z) :=
    Quot.sound hRel
  rw [hp,hq,P.fullRawSewing_old,P.fullRawSewing_old]
  exact congrArg
    (fun v : pl.CutGlued => (Sum.inl (⟨u,v⟩ : P.TotalPoints) :
      P.ExtendedPoints)) hEq

/-- The unique central limiting seam pair is exactly the
same old physical central marked node, not a second origin. -/
theorem OriginalFixedTwoCurvePlumbing.fullSeamRawPair_sameSewn_zero
    (s : P.FullPhysicalSeam) (ht : s.val.1.val = 0) :
    P.fullRawSewing (P.fullSeamPlusRaw s) =
      P.fullRawSewing (P.fullSeamMinusRaw s) := by
  obtain ⟨hp,hq⟩ := P.fullSeamRawPair_at_zero s ht
  rw [hp,hq,P.fullRawSewing_centralPlus,
    P.fullRawSewing_centralMinus]
  exact congrArg Sum.inr P.central_marked_equal

/-- FULL ORIGINAL PHYSICAL SEAM GRAPH SOUNDNESS including
the shrinking limit t=0. Every genuine balanced physical
pair from the compact full-disk coordinate space is
identified by the SAME literal old sewn relation. -/
theorem OriginalFixedTwoCurvePlumbing.fullSeamRawPair_sameSewn
    (s : P.FullPhysicalSeam) :
    P.fullRawSewing (P.fullSeamPlusRaw s) =
      P.fullRawSewing (P.fullSeamMinusRaw s) := by
  by_cases ht : s.val.1.val = 0
  · exact P.fullSeamRawPair_sameSewn_zero s ht
  · exact P.fullSeamRawPair_sameSewn_nonzero s ht

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
