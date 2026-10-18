module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeNoncentralComparison
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralMarkedNodeTopology
public import RequestProject.Archimedean.ComplexFibreLineFrameCharts
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

set_option autoImplicit false

/-!
# ATTACH BOTH AXES OF zw=0 TO THE TWO ACTUAL ORIGINAL MARKED CURVES

The central node local analytic model has now been
constructed from the SAME original marked chart outer
cutoffs, with a genuine local total parameter t=zw.
Its central fibre is the union of EXACTLY the z-axis
and w-axis meeting at (0,0).

The Wentworth central point-set source already constructs
the actual ORIGINAL central quotient of the TWO FULL
uncut smooth projective complex-fibre curve point spaces,
identifying ONLY their SAME original marked centers.

This module attaches the newly constructed LOCAL axes
to that PREVIOUS real central quotient:

* For |z|<exp(b_plus), the z-axis (z,0) maps to
      centralPlus(originalPlusMarkedChart.symm z).
* For |w|<exp(b_minus), the w-axis (0,w) maps to
      centralMinus(originalMinusMarkedChart.symm w).

The original marked coordinate maps are precisely
the already constructed original complex-fibre chosen
frame-subordinate charts; the original marked center
has coordinate zero, and the inverse chart sends
0 to that SAME original center.

Using the PREVIOUS central quotient cross-equivalence
theorem, the two actual axis maps have a COMMON
image point IF AND ONLY IF z=w=0. Each branch map is
INJECTIVE because the original full curve inclusions
do not collapse and the marked-chart inverse is
injective on its actual target.

Therefore the central local model has a genuine
ORIGINAL-GEOMETRY normalization/branch ATTACHMENT
at the point-set level: the unique local axes node
maps to exactly the one original marked-point quotient
node, not to a new arbitrary doubled-origin space.

The desired local analytic structure sheaf and global
t=0 proper smoothing still require constructing the
topological/holomorphic pushout of these explicit
branch maps with the old noncentral family.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a0 : ℝ} (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance markedOriginalPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance markedOriginalMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- The exact original positive disk coordinate domain
used on the central NODE z-axis, bounded by the actual
pre-existing positive marked-chart outer cutoff. -/
abbrev OriginalFixedTwoCurvePlumbing.CentralPlusCoordinate :=
  {z : ℂ // ‖z‖ < Real.exp P.plus.b}

/-- The old negative original marked chart's actual disk,
used to attach the OTHER central coordinate axis. -/
abbrev OriginalFixedTwoCurvePlumbing.CentralMinusCoordinate :=
  {w : ℂ // ‖w‖ < Real.exp P.minus.b}

/-- Each original local positive disk point is in the
TRUE original plus marked chart TARGET, by the
unchanged original large closed-disk chart hypothesis. -/
theorem OriginalFixedTwoCurvePlumbing.centralPlusCoordinate_mem_target
    (z : P.CentralPlusCoordinate) :
    z.val ∈ P.plus.originalChart.target := by
  exact P.plus.hB (by
    change ‖z.val‖ ≤ Real.exp P.plus.b
    exact z.property.le)

/-- The other original marked disk really lies in the
old negative chosen original holomorphic chart. -/
theorem OriginalFixedTwoCurvePlumbing.centralMinusCoordinate_mem_target
    (w : P.CentralMinusCoordinate) :
    w.val ∈ P.minus.originalChart.target := by
  exact P.minus.hB (by
    change ‖w.val‖ ≤ Real.exp P.minus.b
    exact w.property.le)

/-- ACTUAL original central z-axis branch inclusion into
the SAME central compact-curve marked node quotient,
using the original plus compact curve inverse coordinate. -/
noncomputable def OriginalFixedTwoCurvePlumbing.centralPlusBranchToOriginal
    (z : P.CentralPlusCoordinate) : P.CentralPoints :=
  P.centralPlus (P.plus.originalChart.symm z.val)

/-- ACTUAL original central w-axis branch inclusion into
the SAME original central compact-curve quotient. -/
noncomputable def OriginalFixedTwoCurvePlumbing.centralMinusBranchToOriginal
    (w : P.CentralMinusCoordinate) : P.CentralPoints :=
  P.centralMinus (P.minus.originalChart.symm w.val)

/-- Zero belongs to BOTH actual original marked coordinate
disk sources, with no arbitrary local formal point chosen. -/
def OriginalFixedTwoCurvePlumbing.centralPlusZero :
    P.CentralPlusCoordinate :=
  ⟨0,by simp [Real.exp_pos]⟩

def OriginalFixedTwoCurvePlumbing.centralMinusZero :
    P.CentralMinusCoordinate :=
  ⟨0,by simp [Real.exp_pos]⟩

/-- The original PLUS marked compact-curve center has
EXACT local complex coordinate zero in the old
original projective curve chosen chart. -/
theorem OriginalFixedTwoCurvePlumbing.originalPlusMarked_center_zero :
    P.plus.originalChart P.plus.j.center = 0 := by
  exact complexFibreLineFrameChart_center P.plus.C σ
    P.plus.hSmooth
    (SheafOfModules.unit P.plus.C.X.ringCatSheaf) P.plus.j

/-- The independent original negative marked center
is also zero in its OWN old original complex chart. -/
theorem OriginalFixedTwoCurvePlumbing.originalMinusMarked_center_zero :
    P.minus.originalChart P.minus.j.center = 0 := by
  exact complexFibreLineFrameChart_center P.minus.C σ
    P.minus.hSmooth
    (SheafOfModules.unit P.minus.C.X.ringCatSheaf) P.minus.j

/-- The original positive holomorphic inverse chart at
complex zero is EXACTLY the OLD positive marked center,
not an independent point introduced with the local axes. -/
theorem OriginalFixedTwoCurvePlumbing.originalPlusMarked_symm_zero :
    P.plus.originalChart.symm 0 = P.plus.j.center := by
  have h : P.plus.j.center ∈ P.plus.originalChart.source :=
    complexFibreLineFrameChart_mem_source P.plus.C σ
      P.plus.hSmooth
      (SheafOfModules.unit P.plus.C.X.ringCatSheaf) P.plus.j
  rw [← P.originalPlusMarked_center_zero]
  exact P.plus.originalChart.left_inv h

/-- Likewise the original negative marked chart inverse
at the local node origin recovers the SAME old negative center. -/
theorem OriginalFixedTwoCurvePlumbing.originalMinusMarked_symm_zero :
    P.minus.originalChart.symm 0 = P.minus.j.center := by
  have h : P.minus.j.center ∈ P.minus.originalChart.source :=
    complexFibreLineFrameChart_mem_source P.minus.C σ
      P.minus.hSmooth
      (SheafOfModules.unit P.minus.C.X.ringCatSheaf) P.minus.j
  rw [← P.originalMinusMarked_center_zero]
  exact P.minus.originalChart.left_inv h

/-- The central plus z-axis origin maps to the old ORIGINAL
marked-point quotient node, with exactly its old chosen center. -/
theorem OriginalFixedTwoCurvePlumbing.centralPlusBranch_zero_node :
    P.centralPlusBranchToOriginal P.centralPlusZero =
      P.centralNode := by
  change P.centralPlus (P.plus.originalChart.symm 0) =
    P.centralPlus P.plus.j.center
  rw [P.originalPlusMarked_symm_zero]

/-- The central negative w-axis origin maps to EXACTLY
the SAME original marked-point quotient node. -/
theorem OriginalFixedTwoCurvePlumbing.centralMinusBranch_zero_node :
    P.centralMinusBranchToOriginal P.centralMinusZero =
      P.centralNode := by
  change P.centralMinus (P.minus.originalChart.symm 0) =
    P.centralPlus P.plus.j.center
  rw [P.originalMinusMarked_symm_zero]
  exact P.central_marked_equal.symm

/-- The ACTUAL original positive central branch map
is INJECTIVE: the old original curve survives without
same-component collapse in the central quotient and the
old marked chart inverse is injective on the disk target. -/
theorem OriginalFixedTwoCurvePlumbing.centralPlusBranch_injective :
    Function.Injective P.centralPlusBranchToOriginal := by
  intro z w h
  have hp := P.centralPlus_injective h
  have hz := congrArg P.plus.originalChart hp
  rw [P.plus.originalChart.right_inv
        (P.centralPlusCoordinate_mem_target z),
      P.plus.originalChart.right_inv
        (P.centralPlusCoordinate_mem_target w)] at hz
  exact Subtype.ext hz

/-- The negative original compact curve central branch
also injects, without collapsing its marked points. -/
theorem OriginalFixedTwoCurvePlumbing.centralMinusBranch_injective :
    Function.Injective P.centralMinusBranchToOriginal := by
  intro z w h
  have hp := P.centralMinus_injective h
  have hz := congrArg P.minus.originalChart hp
  rw [P.minus.originalChart.right_inv
        (P.centralMinusCoordinate_mem_target z),
      P.minus.originalChart.right_inv
        (P.centralMinusCoordinate_mem_target w)] at hz
  exact Subtype.ext hz

/-- TWO ORIGINAL central local branches have the SAME
global old central-quotient point IF AND ONLY IF
both original complex coordinates are ZERO. This
identifies the unique local ordinary-double-point
with the old pair of true marked original curve centers. -/
theorem OriginalFixedTwoCurvePlumbing.centralBranches_cross_iff_zero
    (z : P.CentralPlusCoordinate)
    (w : P.CentralMinusCoordinate) :
    P.centralPlusBranchToOriginal z =
        P.centralMinusBranchToOriginal w ↔
      z.val = 0 ∧ w.val = 0 := by
  constructor
  · intro heq
    obtain ⟨hp,hm⟩ :=
      (P.central_cross_iff
        (P.plus.originalChart.symm z.val)
        (P.minus.originalChart.symm w.val)).mp heq
    have hz := congrArg P.plus.originalChart hp
    have hw := congrArg P.minus.originalChart hm
    rw [P.plus.originalChart.right_inv
          (P.centralPlusCoordinate_mem_target z),
        P.originalPlusMarked_center_zero] at hz
    rw [P.minus.originalChart.right_inv
          (P.centralMinusCoordinate_mem_target w),
        P.originalMinusMarked_center_zero] at hw
    exact ⟨hz,hw⟩
  · rintro ⟨hz,hw⟩
    have hzp : z = P.centralPlusZero := Subtype.ext hz
    have hwm : w = P.centralMinusZero := Subtype.ext hw
    rw [hzp,hwm,P.centralPlusBranch_zero_node,
      P.centralMinusBranch_zero_node]

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
