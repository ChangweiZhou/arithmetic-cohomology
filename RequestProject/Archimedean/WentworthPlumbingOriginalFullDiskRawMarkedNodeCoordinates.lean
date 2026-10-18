module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawReciprocalContinuousOn
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawSewing
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeAnalyticLocal
public import Mathlib.Topology.ContinuousOn

set_option autoImplicit false

/-!
# TRUE ORIGINAL RAW MARKED-CURVE NODE COORDINATES, JOINTLY CONTINUOUS THROUGH t=0

The previous source built ONE compact original full-disk moving-cut
raw family, a parameter-preserving, SURJECTIVE physical fullRawSewing
map, and a `ContinuousOn` extension of the true reciprocal
(t,z)↦t/z on the PHYSICAL retained wedge |t|≤|z|², including
the marked central node (0,0).

This module transports that genuine physical reciprocal through
the ACTUAL original plus/minus compact projective complex curve
marked charts, rather than assuming a free charted family.

For each ORIGINAL curve, select source pairs (t,p) where:
  - p is the SAME unchanged original smooth projective curve point;
  - (t,p) survives the genuine physical balanced moving cut;
  - p belongs to its unchanged marked coordinate chart source;
  - |marked(p)| is below that curve's actual outer chart radius;
  - |R(t,marked(p))| is below the OTHER curve's outer chart radius.

These true local domains contain the corresponding actual central
original marked centers and are the precise raw coordinate regions
on which an attached point lies in the constructed node chart Ω.

Define the POSITIVE original node coordinate
       (z,R(t,z))  with z = oldPlusMarked(p),
and the NEGATIVE original node coordinate
       (R(t,w),w)  with w = oldMinusMarked(q).
The original cut condition supplies the physical wedge required
by the already source-proved `ContinuousOn R W`. Both map into
the PREVIOUS exact original local node region Ω, and both are
jointly CONTINUOUS as functions on their true raw domains.

Both preserve the ORIGINAL complex parameter literally:
       z*R(t,z)=t and R(t,w)*w=t
even at the central node.

The subsequent theorem must still establish that these locally
continuous raw marked coordinate maps NAME THE SAME points as
the previously constructed literal fullRawSewing quotient map.
Their mere existence does not assert global properness.

SOURCE ONLY; no Lean/lake compilation, CI/Actions, axiom audit
or new Git branch.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance fullRawMarkedPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance fullRawMarkedMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- ACTUAL original retained positive marked chart points for which
the forced physical reciprocal gives a point of the SAME original
analytic smoothing Ω. No unrelated annulus carrier is introduced. -/
def OriginalFixedTwoCurvePlumbing.fullPlusRawNodeSet :
    Set (P.FullParameter × ComplexRationalPoint P.plus.C σ) :=
  {x |
    (x.1, Sum.inl x.2) ∈ P.fullAllowedFixed ∧
    x.2 ∈ P.plus.originalChart.source ∧
    ‖P.plus.originalChart x.2‖ < Real.exp P.plus.b ∧
    ‖originalRawExtendedReciprocal
      (x.1.val,P.plus.originalChart x.2)‖ <
      Real.exp P.minus.b}

/-- Independently, the genuine negative original curve's local
retained marked points where (R(t,w),w) belongs to Ω. -/
def OriginalFixedTwoCurvePlumbing.fullMinusRawNodeSet :
    Set (P.FullParameter × ComplexRationalPoint P.minus.C σ) :=
  {x |
    (x.1, Sum.inr x.2) ∈ P.fullAllowedFixed ∧
    x.2 ∈ P.minus.originalChart.source ∧
    ‖P.minus.originalChart x.2‖ < Real.exp P.minus.b ∧
    ‖originalRawExtendedReciprocal
      (x.1.val,P.minus.originalChart x.2)‖ <
      Real.exp P.plus.b}

abbrev OriginalFixedTwoCurvePlumbing.FullPlusRawNode :=
  {x : P.FullParameter × ComplexRationalPoint P.plus.C σ //
    x ∈ P.fullPlusRawNodeSet}

abbrev OriginalFixedTwoCurvePlumbing.FullMinusRawNode :=
  {x : P.FullParameter × ComplexRationalPoint P.minus.C σ //
    x ∈ P.fullMinusRawNodeSet}

/-- The original physical retained plus cut inequality embeds the
true raw marked-coordinate pair (t,z) in the EXACT wedge where
the extended reciprocal is jointly continuous. -/
theorem OriginalFixedTwoCurvePlumbing.fullPlusRawNode_wedge
    (x : P.FullPlusRawNode) :
    (x.val.1.val,P.plus.originalChart x.val.2) ∈
      originalRawReciprocalWedge := by
  change ‖x.val.1.val‖ ≤
    ‖P.plus.originalChart x.val.2‖ ^ 2
  exact P.fullAllowed_plus_sq_bound x.val.1 x.val.2
    x.property.1 x.property.2.1

theorem OriginalFixedTwoCurvePlumbing.fullMinusRawNode_wedge
    (x : P.FullMinusRawNode) :
    (x.val.1.val,P.minus.originalChart x.val.2) ∈
      originalRawReciprocalWedge := by
  change ‖x.val.1.val‖ ≤
    ‖P.minus.originalChart x.val.2‖ ^ 2
  exact P.fullAllowed_minus_sq_bound x.val.1 x.val.2
    x.property.1 x.property.2.1

/-- ACTUAL positive marked original complex coordinates become
the two variables (z,w) with w=R(t,z). The smoothing equation
z*w=t is enforced by the real physical moving-cut condition. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fullPlusRawNodeCoordinate
    (x : P.FullPlusRawNode) : P.CentralNodeLocal := by
  let z : ℂ := P.plus.originalChart x.val.2
  let w : ℂ :=
    originalRawExtendedReciprocal (x.val.1.val,z)
  have hEq : z*w = x.val.1.val :=
    originalRawWedge_product _ (P.fullPlusRawNode_wedge x)
  refine ⟨(z,w),?_⟩
  exact ⟨x.property.2.2.1,x.property.2.2.2,
    by rw [hEq]; exact x.val.1.property⟩

/-- True negative marked curve node coordinate, where the OLD
negative marked variable is w and z is the reciprocal R(t,w). -/
noncomputable def OriginalFixedTwoCurvePlumbing.fullMinusRawNodeCoordinate
    (x : P.FullMinusRawNode) : P.CentralNodeLocal := by
  let w : ℂ := P.minus.originalChart x.val.2
  let z : ℂ :=
    originalRawExtendedReciprocal (x.val.1.val,w)
  have hEq : z*w = x.val.1.val :=
    mul_comm w z ▸
      originalRawWedge_product _
        (P.fullMinusRawNode_wedge x)
  refine ⟨(z,w),?_⟩
  exact ⟨x.property.2.2.2,x.property.2.2.1,
    by rw [hEq]; exact x.val.1.property⟩

/-- The physical smoothing parameter agrees LITERALLY with
z*w on the original positive marked raw cut including t=0. -/
theorem OriginalFixedTwoCurvePlumbing.fullPlusRawNodeCoordinate_parameter
    (x : P.FullPlusRawNode) :
    P.centralNodeParameter (P.fullPlusRawNodeCoordinate x) =
      x.val.1.val :=
  originalRawWedge_product _ (P.fullPlusRawNode_wedge x)

theorem OriginalFixedTwoCurvePlumbing.fullMinusRawNodeCoordinate_parameter
    (x : P.FullMinusRawNode) :
    P.centralNodeParameter (P.fullMinusRawNodeCoordinate x) =
      x.val.1.val := by
  exact (mul_comm _ _).trans
    (originalRawWedge_product _
      (P.fullMinusRawNode_wedge x))

/-- The actual original marked coordinate varies continuously in
both complex t and old positive projective curve point on its
TRUE raw marked source. -/
theorem OriginalFixedTwoCurvePlumbing.fullPlusRawNode_marked_continuous :
    Continuous (fun x : P.FullPlusRawNode =>
      (x.val.1.val,P.plus.originalChart x.val.2)) := by
  have hT : Continuous
      (fun x : P.FullPlusRawNode => x.val.1.val) :=
    continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)
  have hP : Continuous
      (fun x : P.FullPlusRawNode => x.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hZ : Continuous
      (fun x : P.FullPlusRawNode =>
        P.plus.originalChart x.val.2) :=
    P.plus.originalChart.continuousOn.comp_continuous hP
      (fun x => x.property.2.1)
  exact hT.prodMk hZ

theorem OriginalFixedTwoCurvePlumbing.fullMinusRawNode_marked_continuous :
    Continuous (fun x : P.FullMinusRawNode =>
      (x.val.1.val,P.minus.originalChart x.val.2)) := by
  have hT : Continuous
      (fun x : P.FullMinusRawNode => x.val.1.val) :=
    continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)
  have hP : Continuous
      (fun x : P.FullMinusRawNode => x.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hW : Continuous
      (fun x : P.FullMinusRawNode =>
        P.minus.originalChart x.val.2) :=
    P.minus.originalChart.continuousOn.comp_continuous hP
      (fun x => x.property.2.1)
  exact hT.prodMk hW

/-- REAL original raw PLUS→analytic node coordinate is jointly
CONTINUOUS in the complex smoothing parameter AND in the
unchanged original projective curve point, even at the node.
This is the exact pulled-back physical wedge limit, not a
fixed-t or separately continuous statement. -/
theorem OriginalFixedTwoCurvePlumbing.fullPlusRawNodeCoordinate_continuous :
    Continuous P.fullPlusRawNodeCoordinate := by
  let F : P.FullPlusRawNode → ℂ × ℂ :=
    fun x => (x.val.1.val,P.plus.originalChart x.val.2)
  have hF : Continuous F := P.fullPlusRawNode_marked_continuous
  have hW : ∀ x : P.FullPlusRawNode,
      F x ∈ originalRawReciprocalWedge :=
    P.fullPlusRawNode_wedge
  have hR : Continuous
      (fun x : P.FullPlusRawNode =>
        originalRawExtendedReciprocal (F x)) :=
    originalRawExtendedReciprocal_continuousOn_wedge.comp_continuous
      hF hW
  apply continuous_subtype_mk
  exact (continuous_snd.comp hF).prodMk hR

/-- Same genuine original negative raw node coordinate continuity,
with the original negative old marked w and true reciprocal t/w,
not an independent analytic surface or an antiholomorphic map. -/
theorem OriginalFixedTwoCurvePlumbing.fullMinusRawNodeCoordinate_continuous :
    Continuous P.fullMinusRawNodeCoordinate := by
  let F : P.FullMinusRawNode → ℂ × ℂ :=
    fun x => (x.val.1.val,P.minus.originalChart x.val.2)
  have hF : Continuous F := P.fullMinusRawNode_marked_continuous
  have hW : ∀ x : P.FullMinusRawNode,
      F x ∈ originalRawReciprocalWedge :=
    P.fullMinusRawNode_wedge
  have hR : Continuous
      (fun x : P.FullMinusRawNode =>
        originalRawExtendedReciprocal (F x)) :=
    originalRawExtendedReciprocal_continuousOn_wedge.comp_continuous
      hF hW
  apply continuous_subtype_mk
  exact hR.prodMk (continuous_snd.comp hF)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
