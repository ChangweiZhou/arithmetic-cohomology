module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointReciprocalPartial
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointPlusCoreNeckAnalytic
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointMinusCoreNeckAnalytic

set_option autoImplicit false

/-!
# BOTH TRUE REVERSE RELATIVE NECK-TO-ORIGINAL-CORE CHART TRANSITIONS ARE ANALYTIC

The positive and negative original chosen-core -> joint-neck
transitions have now been identified analytically on their
entire real sewn partial-homeomorphism overlap sources,
using genuine original fixed curve points and the physical
quotient relation rather than model formulas.

A holomorphic total-space atlas requires BOTH directions.
Instead of invoking an abstract inverse-function theorem
or postulating analytic inverses on the sewn quotient, this
source constructs actual ORIGINAL complex analytic partial
maps whose inverses are already known:

POSITIVE original comparison:
  R_plus = (identity on complex parameter t)
                  × (old chosen-to-marked plus chart).
The inverse is the product of identity and the ALREADY
PROVED original marked-to-chosen holomorphic transition.

NEGATIVE original comparison:
  R_minus = [identity × (old chosen-to-marked minus chart)]
                 .trans [ACTUAL two-variable reciprocal
                         (t,w) -> (t,t/w)].
Its inverse is the genuine ORIGINAL two-variable reciprocal
followed by the original marked-to-chosen inverse, both
holomorphic on their real open partial domains.

The actual sewn positive/negative transitions T_plus/minus
were proved to have T.source⊆R.source and T=R on their
WHOLE sources. A general two-variable exact inverse
comparison lemma proves that T.symm coincides with R.symm
on T.target and its target is included in R.target.
Thus the two real sewn reverse transitions inherit
analyticity on their ENTIRE actual full sources.

No holomorphic atlas compatibility is introduced as an
assumption, and the original real complex parameter t is
unchanged throughout the transition. Together with the
old same-core and opposite-core cases these complete the
nontrivial original joint-core/neck analytic inputs for
the final total `IsManifold` producer.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

/-- The exact TWO-COMPLEX-DIMENSIONAL original inverse-chart
comparison lemma. A restriction of a holomorphic genuine
open partial homeomorphism on a smaller REAL source, with
LITERAL equality of its coordinate function, has a reverse
transition analytic on its WHOLE true open target.

The proof derives both inverse equality and target inclusion
from the actual partial equivalence inverse laws. No
independent differentiability of the unknown inverse T.symm
is postulated. -/
theorem analyticTransition_originalRelativeReverse
    (T R : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ))
    (hSub : T.source ⊆ R.source)
    (hEq : Set.EqOn T R T.source)
    (hRInv : AnalyticOnNhd ℂ R.symm R.target) :
    AnalyticOnNhd ℂ T.symm T.target := by
  have hTarget : T.target ⊆ R.target := by
    intro y hy
    let x : ℂ × ℂ := T.symm y
    have hx : x ∈ T.source := T.map_target hy
    have hrx : x ∈ R.source := hSub hx
    have hTR : T x = R x := hEq hx
    have hRy : R x = y :=
      hTR.symm.trans (T.right_inv hy)
    rw [← hRy]
    exact R.map_source hrx
  have hInverseEq : Set.EqOn T.symm R.symm T.target := by
    intro y hy
    let x : ℂ × ℂ := T.symm y
    have hx : x ∈ T.source := T.map_target hy
    have hrx : x ∈ R.source := hSub hx
    have hTR : T x = R x := hEq hx
    have hRy : R x = y :=
      hTR.symm.trans (T.right_inv hy)
    have hRback : R.symm y = x := by
      rw [← hRy]
      exact R.left_inv hrx
    exact hRback.symm
  exact AnalyticOnNhd.congr T.symm.open_source
    (hRInv.mono hTarget) hInverseEq

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance jointRelativeInversePlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance jointRelativeInverseMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance jointRelativeInverseSewnTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology

/-- The ACTUAL physical joint neck -> ORIGINAL plus chosen
relative core chart transition is jointly COMPLEX ANALYTIC
on the entire source of the real sewn transition.

The proof transports the independently proved ORIGINAL
marked-to-chosen analytic inverse via the exact
positive comparison on the SAME original quotient point. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeck_to_plusRelative_analytic
    (base : P.JointNeckCoordinate) (anchor : P.FixedPlusCore) :
    let T := (P.jointNeckOpenChartAt base).symm.trans
      (P.fixedPlusRelativeChartAt anchor)
    AnalyticOnNhd ℂ T T.source := by
  let old := complexFibreGlobalChartAt
    P.plus.C σ P.plus.hSmooth anchor.2.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans P.plus.originalChart
  let R : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    (OpenPartialHomeomorph.refl ℂ).prod F
  let T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    (P.fixedPlusRelativeChartAt anchor).symm.trans
      (P.jointNeckOpenChartAt base)
  obtain ⟨hScalar,hValue⟩ :=
    P.plusRelative_to_neck_comparison anchor base
  have hSource : T.source ⊆ R.source := by
    intro w hw
    change w.1 ∈ Set.univ ∧ w.2 ∈ F.source
    exact ⟨trivial,hScalar hw⟩
  have hEq : Set.EqOn T R T.source := by
    intro w hw
    have h := hValue hw
    change T w = (w.1,F w.2) at h
    change T w = (w.1,F w.2)
    exact h
  have hOriginalInv :
      AnalyticOnNhd ℂ F.symm F.target :=
    P.plus.originalMarked_to_chosen_analyticOnNhd anchor.2.val
  have hId :
      AnalyticOnNhd ℂ (OpenPartialHomeomorph.refl ℂ)
        (OpenPartialHomeomorph.refl ℂ).source :=
    fun _ _ => analyticAt_id
  have hRInv :
      AnalyticOnNhd ℂ R.symm R.target := by
    change AnalyticOnNhd ℂ
      ((OpenPartialHomeomorph.refl ℂ).prod F.symm)
      ((OpenPartialHomeomorph.refl ℂ).prod F.symm).source
    exact analyticTransition_originalProd
      (OpenPartialHomeomorph.refl ℂ) F.symm hId hOriginalInv
  change AnalyticOnNhd ℂ T.symm T.target
  exact analyticTransition_originalRelativeReverse
    T R hSource hEq hRInv

/-- On the REAL ORIGINAL negative compact-curve core,
the exact two-variable comparison is a composition of
the ORIGINAL negative chosen-to-marked chart and the
actual noncentral holomorphic relative reciprocal. -/
theorem OriginalFixedTwoCurvePlumbing.minusRelative_originalPartialComparison
    (anchor : P.FixedMinusCore) (base : P.JointNeckCoordinate) :
    let old := complexFibreGlobalChartAt
      P.minus.C σ P.minus.hSmooth anchor.2.val
    let F := old.symm.trans P.minus.originalChart
    let R := ((OpenPartialHomeomorph.refl ℂ).prod F).trans
      originalJointReciprocalOpenPartial
    let T := (P.fixedMinusRelativeChartAt anchor).symm.trans
      (P.jointNeckOpenChartAt base)
    T.source ⊆ R.source ∧ Set.EqOn T R T.source := by
  let old := complexFibreGlobalChartAt
    P.minus.C σ P.minus.hSmooth anchor.2.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans P.minus.originalChart
  let B : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    (OpenPartialHomeomorph.refl ℂ).prod F
  let U : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    originalJointReciprocalOpenPartial
  let R : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    B.trans U
  let T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    (P.fixedMinusRelativeChartAt anchor).symm.trans
      (P.jointNeckOpenChartAt base)
  obtain ⟨hScalar,hValue⟩ :=
    P.minusRelative_to_neck_comparison anchor base
  have hSource : T.source ⊆ R.source := by
    intro w hw
    have hs := hScalar hw
    have ht : w.1 ≠ 0 := by
      obtain ⟨x,tz,hOld,hMarked,hWV,hNeck,hZ⟩ :=
        P.minusRelativeNeck_overlap_witness anchor base w hw
      rw [hWV]
      exact x.1.property.1
    change w ∈ B.source ∧ B w ∈ U.source
    constructor
    · change w.1 ∈ Set.univ ∧ w.2 ∈ F.source
      exact ⟨trivial,hs.1⟩
    · change w.1 ≠ 0 ∧ F w.2 ≠ 0
      exact ⟨ht,hs.2⟩
  have hEq : Set.EqOn T R T.source := by
    intro w hw
    have h := hValue hw
    change T w = (w.1,w.1/F w.2) at h
    change T w = (w.1,w.1/F w.2)
    exact h
  exact ⟨hSource,hEq⟩

/-- The ACTUAL physical joint neck -> ORIGINAL negative chosen
relative core chart transition is jointly COMPLEX ANALYTIC
on its ENTIRE real partial-homeomorphism source.

The inverse of the actual original comparison map is
  (t,z) -> (t,oldMarkedToChosen(t/z)),
constructed from the REAL original two-variable reciprocal
partial homeomorphism and the original unchanged
marked-to-chosen holomorphic chart. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeck_to_minusRelative_analytic
    (base : P.JointNeckCoordinate) (anchor : P.FixedMinusCore) :
    let T := (P.jointNeckOpenChartAt base).symm.trans
      (P.fixedMinusRelativeChartAt anchor)
    AnalyticOnNhd ℂ T T.source := by
  let old := complexFibreGlobalChartAt
    P.minus.C σ P.minus.hSmooth anchor.2.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans P.minus.originalChart
  let B : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    (OpenPartialHomeomorph.refl ℂ).prod F
  let U : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    originalJointReciprocalOpenPartial
  let R : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    B.trans U
  let T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    (P.fixedMinusRelativeChartAt anchor).symm.trans
      (P.jointNeckOpenChartAt base)
  obtain ⟨hSource,hSame⟩ :=
    P.minusRelative_originalPartialComparison anchor base
  have hFInv :
      AnalyticOnNhd ℂ F.symm F.target :=
    P.minus.originalMarked_to_chosen_analyticOnNhd anchor.2.val
  have hId :
      AnalyticOnNhd ℂ (OpenPartialHomeomorph.refl ℂ)
        (OpenPartialHomeomorph.refl ℂ).source :=
    fun _ _ => analyticAt_id
  have hBInv :
      AnalyticOnNhd ℂ B.symm B.target := by
    change AnalyticOnNhd ℂ
      ((OpenPartialHomeomorph.refl ℂ).prod F.symm)
      ((OpenPartialHomeomorph.refl ℂ).prod F.symm).source
    exact analyticTransition_originalProd
      (OpenPartialHomeomorph.refl ℂ) F.symm hId hFInv
  have hUInv :
      AnalyticOnNhd ℂ U.symm U.target :=
    originalJointReciprocalOpenPartial_symm_analytic
  have hRInv :
      AnalyticOnNhd ℂ R.symm R.target := by
    change AnalyticOnNhd ℂ (U.symm.trans B.symm)
      (U.symm.trans B.symm).source
    exact analyticTransition_originalRelativeTrans
      U.symm B.symm hUInv hBInv
  change AnalyticOnNhd ℂ T.symm T.target
  exact analyticTransition_originalRelativeReverse
    T R hSource hSame hRInv

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
