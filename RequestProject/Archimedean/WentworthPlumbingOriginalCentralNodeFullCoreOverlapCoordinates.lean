module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedCoreOldOpenSlices
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeAnalyticLocal
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedFixedCoreSource
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralTopologyWithCores

set_option autoImplicit false

/-!
# TRUE OPEN NODE-TO-ORIGINAL-FIXED-CORE TWO-VARIABLE OVERLAP MAPS

The repaired original unpunctured topology uses BOTH full-disk
fixed exterior products, the old sewn noncentral family, its
central marked Quot, and the real holomorphic node region Ω.

To check openness of the old-core images against the NEW local Ω
source, we need the exact SAME-GEOMETRY coordinate changes on the
overlap between the local analytic node and the fixed ORIGINAL
curve exteriors. There is no need to choose new Riemann surfaces.

The fixed initial marked radius is R0=exp(a0). The open node
subsets
  Ω_plus  = {(z,w)∈Ω : R0<|z|},
  Ω_minus = {(z,w)∈Ω : R0<|w|}
are ACTUAL opens of the two-dimensional complex node domain.
They exclude the node (0,0) and lie in the unchanged original
fixed-plus or fixed-minus exterior, respectively, under the
ORIGINAL marked inverse complex curve charts.

The explicitly defined maps to the original full-disk fixed
curve product sources are:
  Ω_plus  → D×C_plus^exterior, (z,w)↦(t=zw, oldChartPlus.symm z),
  Ω_minus → D×C_minus^exterior,(z,w)↦(t=zw, oldChartMinus.symm w).

We prove the original marked inverse points are indeed OUTSIDE
the initial marked closed disk using the old chart's genuine
right inverse and |z|>R0 or |w|>R0, not by an arbitrary cut-set
inclusion. Both maps are JOINTLY CONTINUOUS, preserve the SAME
original complex parameter t=zw, and invert the unchanged
original marked chart coordinate on their entire domains.

This is the coordinate-level original old-core ↔ node overlap
interface. The final global equality
  extendedCoreIntoTotal(nodeToCore(zw)) = centralLocalIntoExtended zw
and the reverse implication from arbitrary sewn quotient points
remain to be proved before claiming the full-core OPEN EMBEDDINGS
in the corrected final topology.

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

local instance nodeToFullOriginalPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance nodeToFullOriginalMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- OPEN real original positive fixed-core overlap INSIDE the
same two-complex-dimensional central node chart Ω. -/
def OriginalFixedTwoCurvePlumbing.nodePlusCoreDomain :
    Set P.CentralNodeLocal :=
  {zw | Real.exp a0 < ‖zw.val.1‖}

/-- OPEN original negative fixed-core overlap of the SAME
actual local nodal smoothing, using the true minus coordinate. -/
def OriginalFixedTwoCurvePlumbing.nodeMinusCoreDomain :
    Set P.CentralNodeLocal :=
  {zw | Real.exp a0 < ‖zw.val.2‖}

theorem OriginalFixedTwoCurvePlumbing.nodePlusCoreDomain_isOpen :
    IsOpen P.nodePlusCoreDomain := by
  exact isOpen_lt continuous_const
    (continuous_norm.comp
      (continuous_fst.comp continuous_subtype_val))

theorem OriginalFixedTwoCurvePlumbing.nodeMinusCoreDomain_isOpen :
    IsOpen P.nodeMinusCoreDomain := by
  exact isOpen_lt continuous_const
    (continuous_norm.comp
      (continuous_snd.comp continuous_subtype_val))

/-- Actual original marked PLUS coordinate disk membership:
the same local z lies in the UNCHANGED projective-curve
marked chart target by the original cap's outer cutoff. -/
theorem OriginalFixedTwoCurvePlumbing.nodePlusCore_z_mem_target
    (zw : P.CentralNodeLocal) :
    zw.val.1 ∈ P.plus.originalChart.target := by
  apply P.plus.hB
  change ‖zw.val.1‖ ≤ Real.exp P.plus.b
  exact zw.property.1.le

theorem OriginalFixedTwoCurvePlumbing.nodeMinusCore_w_mem_target
    (zw : P.CentralNodeLocal) :
    zw.val.2 ∈ P.minus.originalChart.target := by
  apply P.minus.hB
  change ‖zw.val.2‖ ≤ Real.exp P.minus.b
  exact zw.property.2.1.le

/-- If an ACTUAL node point has |z|>R0, its old positive
marked-chart inverse is in the ORIGINAL positive FIXED
open exterior. It cannot be in the old closed marked
disk, by the genuine old marked-chart inverse laws. -/
theorem OriginalFixedTwoCurvePlumbing.nodePlusCore_originalExterior
    (zw : P.CentralNodeLocal)
    (hz : zw ∈ P.nodePlusCoreDomain) :
    P.plus.originalChart.symm zw.val.1 ∈
      P.plus.originalExteriorOpen := by
  change P.plus.originalChart.symm zw.val.1 ∉
    P.plus.originalClosedDisk
  intro hDisk
  obtain ⟨v,hv,hValue⟩ := hDisk
  have hvTarget : v ∈ P.plus.originalChart.target :=
    P.plus.closedDisk_subset_chart hv
  have hzTarget : zw.val.1 ∈ P.plus.originalChart.target :=
    P.nodePlusCore_z_mem_target zw
  have hVz : v = zw.val.1 := by
    have heq := congrArg P.plus.originalChart hValue
    rwa [P.plus.originalChart.right_inv hvTarget,
      P.plus.originalChart.right_inv hzTarget] at heq
  have hvSmall : ‖v‖ ≤ Real.exp a0 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  have hSmall : ‖zw.val.1‖ ≤ Real.exp a0 := by
    rw [← hVz]
    exact hvSmall
  exact (not_le_of_gt hz) hSmall

/-- Same ACTUAL original negative marked curve exterior
membership for |w|>R0, independently of the plus coordinate. -/
theorem OriginalFixedTwoCurvePlumbing.nodeMinusCore_originalExterior
    (zw : P.CentralNodeLocal)
    (hw : zw ∈ P.nodeMinusCoreDomain) :
    P.minus.originalChart.symm zw.val.2 ∈
      P.minus.originalExteriorOpen := by
  change P.minus.originalChart.symm zw.val.2 ∉
    P.minus.originalClosedDisk
  intro hDisk
  obtain ⟨v,hv,hValue⟩ := hDisk
  have hvTarget : v ∈ P.minus.originalChart.target :=
    P.minus.closedDisk_subset_chart hv
  have hwTarget : zw.val.2 ∈ P.minus.originalChart.target :=
    P.nodeMinusCore_w_mem_target zw
  have hVw : v = zw.val.2 := by
    have heq := congrArg P.minus.originalChart hValue
    rwa [P.minus.originalChart.right_inv hvTarget,
      P.minus.originalChart.right_inv hwTarget] at heq
  have hvSmall : ‖v‖ ≤ Real.exp a0 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  have hSmall : ‖zw.val.2‖ ≤ Real.exp a0 := by
    rw [← hVw]
    exact hvSmall
  exact (not_le_of_gt hw) hSmall

/-- ACTUAL original full-disk PLUS core coordinates of a
real node point on its original marked-plus exterior overlap:
(t=zw, oldOriginalPlusMarkedInverse(z)). -/
noncomputable def OriginalFixedTwoCurvePlumbing.nodePlusCoreCoordinates
    (zw : {u : P.CentralNodeLocal // u ∈ P.nodePlusCoreDomain}) :
    P.ExtendedPlusCore :=
  (⟨zw.val.val.1 * zw.val.val.2,zw.val.property.2.2⟩,
    ⟨P.plus.originalChart.symm zw.val.val.1,
      P.nodePlusCore_originalExterior zw.val zw.property⟩)

/-- Original negative fixed exterior overlap with the SAME
complex base t=zw and OLD negative marked inverse coordinate. -/
noncomputable def OriginalFixedTwoCurvePlumbing.nodeMinusCoreCoordinates
    (zw : {u : P.CentralNodeLocal // u ∈ P.nodeMinusCoreDomain}) :
    P.ExtendedMinusCore :=
  (⟨zw.val.val.1 * zw.val.val.2,zw.val.property.2.2⟩,
    ⟨P.minus.originalChart.symm zw.val.val.2,
      P.nodeMinusCore_originalExterior zw.val zw.property⟩)

/-- The ORIGINAL smoothing parameter stays EXACTLY t=zw
when passing from the local complex node to the real
original positive full-disk fixed exterior source. -/
theorem OriginalFixedTwoCurvePlumbing.nodePlusCoreCoordinates_parameter
    (zw : {u : P.CentralNodeLocal // u ∈ P.nodePlusCoreDomain}) :
    (P.nodePlusCoreCoordinates zw).1.val =
      zw.val.val.1 * zw.val.val.2 := rfl

theorem OriginalFixedTwoCurvePlumbing.nodeMinusCoreCoordinates_parameter
    (zw : {u : P.CentralNodeLocal // u ∈ P.nodeMinusCoreDomain}) :
    (P.nodeMinusCoreCoordinates zw).1.val =
      zw.val.val.1 * zw.val.val.2 := rfl

/-- No extra coordinate choice occurs on the positive original
old compact curve: its unchanged marked chart is EXACTLY z
after conversion to the full-disk original core coordinate. -/
theorem OriginalFixedTwoCurvePlumbing.nodePlusCoreCoordinates_marked
    (zw : {u : P.CentralNodeLocal // u ∈ P.nodePlusCoreDomain}) :
    P.plus.originalChart (P.nodePlusCoreCoordinates zw).2.val =
      zw.val.val.1 :=
  P.plus.originalChart.right_inv
    (P.nodePlusCore_z_mem_target zw.val)

theorem OriginalFixedTwoCurvePlumbing.nodeMinusCoreCoordinates_marked
    (zw : {u : P.CentralNodeLocal // u ∈ P.nodeMinusCoreDomain}) :
    P.minus.originalChart (P.nodeMinusCoreCoordinates zw).2.val =
      zw.val.val.2 :=
  P.minus.originalChart.right_inv
    (P.nodeMinusCore_w_mem_target zw.val)

/-- The t coordinate of the ACTUAL original source map varies
CONTINUOUSLY in both complex node variables (z,w). -/
theorem OriginalFixedTwoCurvePlumbing.nodePlusCoreCoordinates_continuous :
    Continuous P.nodePlusCoreCoordinates := by
  have hz : Continuous
      (fun v : {u : P.CentralNodeLocal // u ∈ P.nodePlusCoreDomain} =>
        v.val.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hw : Continuous
      (fun v : {u : P.CentralNodeLocal // u ∈ P.nodePlusCoreDomain} =>
        v.val.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hT : Continuous
      (fun v : {u : P.CentralNodeLocal // u ∈ P.nodePlusCoreDomain} =>
        (⟨v.val.val.1*v.val.val.2,v.val.property.2.2⟩ :
          P.FullParameter)) := by
    apply continuous_subtype_mk
    exact hz.mul hw
  have hMarked : Continuous
      (fun v : {u : P.CentralNodeLocal // u ∈ P.nodePlusCoreDomain} =>
        P.plus.originalChart.symm v.val.val.1) :=
    P.plus.originalChart.symm.continuousOn.comp_continuous hz
      (fun v => P.nodePlusCore_z_mem_target v.val)
  have hP : Continuous
      (fun v : {u : P.CentralNodeLocal // u ∈ P.nodePlusCoreDomain} =>
        (⟨P.plus.originalChart.symm v.val.val.1,
          P.nodePlusCore_originalExterior v.val v.property⟩ :
          {p : ComplexRationalPoint P.plus.C σ //
             p ∈ P.plus.originalExteriorOpen})) := by
    apply continuous_subtype_mk
    exact hMarked
  exact hT.prodMk hP

/-- The independent OLD negative marked curve yields the
same genuine JOINT complex-node-to-core continuity. -/
theorem OriginalFixedTwoCurvePlumbing.nodeMinusCoreCoordinates_continuous :
    Continuous P.nodeMinusCoreCoordinates := by
  have hz : Continuous
      (fun v : {u : P.CentralNodeLocal // u ∈ P.nodeMinusCoreDomain} =>
        v.val.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hw : Continuous
      (fun v : {u : P.CentralNodeLocal // u ∈ P.nodeMinusCoreDomain} =>
        v.val.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hT : Continuous
      (fun v : {u : P.CentralNodeLocal // u ∈ P.nodeMinusCoreDomain} =>
        (⟨v.val.val.1*v.val.val.2,v.val.property.2.2⟩ :
          P.FullParameter)) := by
    apply continuous_subtype_mk
    exact hz.mul hw
  have hMarked : Continuous
      (fun v : {u : P.CentralNodeLocal // u ∈ P.nodeMinusCoreDomain} =>
        P.minus.originalChart.symm v.val.val.2) :=
    P.minus.originalChart.symm.continuousOn.comp_continuous hw
      (fun v => P.nodeMinusCore_w_mem_target v.val)
  have hP : Continuous
      (fun v : {u : P.CentralNodeLocal // u ∈ P.nodeMinusCoreDomain} =>
        (⟨P.minus.originalChart.symm v.val.val.2,
          P.nodeMinusCore_originalExterior v.val v.property⟩ :
          {p : ComplexRationalPoint P.minus.C σ //
             p ∈ P.minus.originalExteriorOpen})) := by
    apply continuous_subtype_mk
    exact hMarked
  exact hT.prodMk hP

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
