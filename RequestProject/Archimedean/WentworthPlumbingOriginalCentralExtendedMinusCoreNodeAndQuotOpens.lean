module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeMinusCoreOverlapIff
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralFixedExteriorQuotOpens
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralTopologyWithCores

set_option autoImplicit false

/-!
# NEGATIVE ORIGINAL FULL-DISK CORE: arbitrary-open NODE and CENTRAL QUOT tests

The corrected five-source topology on the original unpunctured
family must not merely assume the old fixed original minus exterior
is an open subset of the total family: it must test every actual
negative full-core OPEN subset U against the TRUE node smoothing
and the old central marked quotient.

The prior source has the COMPLETE SAME-POINT equation for the
actual old negative core/real node model:
  extendedMinusCoreIntoTotal(x)=centralLocalIntoExtended(z,w)
    iff |z|>R0 and x=(zw,oldMinusMarkedChart.symm z).
This statement includes ALL noncentral and central points.

Thus the preimage of `extendedMinusCoreIntoTotal '' U`
along the local Ω attachment is LITERALLY the image,
under the OPEN subtype inclusion Ω_minus↪Ω, of
  nodeMinusCoreCoordinates⁻¹(U).
The node-to-core original coordinate map is jointly continuous
on its TRUE Ω_minus domain |z|>R0. Therefore this preimage is OPEN
in Ω for arbitrary open U, with no assumed quotient openness.

On the original central Quot, every full-disk minus core image
point necessarily has t=0, hence has the unchanged original
minus projective-curve point at t=0. Its central preimage is
exactly the centralMinus image of the open slice of U at the
TRUE complex zero parameter. The preceding original
fixed-exterior central-Quot saturation source proved this
central image open, since none of its points is a marked center.

These two genuinely original mathematical preimage tests are
needed before the negative full-disk core is an open embedding.
The old t!=0 preimage was proved in the previous source. The
own-source and disjoint opposite original-core tests remain.

SOURCE ONLY: no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance minusQuotSourceCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance minusQuotOtherCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance minusQuotCentralTopology :
    TopologicalSpace P.CentralPoints := P.centralTopology

/-- For arbitrary negative ORIGINAL full-disk core subset U,
the preimage under the TRUE local analytic zw=t node attachment
is EXACTLY the continuous original core-coordinate pullback
on Ω_minus with real |z|>R0, and is empty outside Ω_minus. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusCore_nodePreimage_eq
    (U : Set P.ExtendedMinusCore) :
    {zw : P.CentralNodeLocal |
      P.centralLocalIntoExtended zw ∈
        P.extendedMinusCoreIntoTotal '' U} =
    Subtype.val ''
      (P.nodeMinusCoreCoordinates ⁻¹' U :
        Set {zw : P.CentralNodeLocal // zw ∈ P.nodeMinusCoreDomain}) := by
  ext zw
  constructor
  · rintro ⟨x,hx,hSame⟩
    obtain ⟨hR,hxEq⟩ :=
      (P.extendedMinusNode_overlap_iff x zw).mp hSame
    refine ⟨⟨zw,hR⟩,?_,rfl⟩
    exact hxEq ▸ hx
  · rintro ⟨v,hU,hVal⟩
    have hv : v.val = zw := hVal
    subst zw
    exact ⟨P.nodeMinusCoreCoordinates v,hU,
      P.nodeMinusCore_actualSameSewnPoint v⟩

/-- MAIN repaired-topology NEGATIVE NODE-source open test:
images of arbitrary original negative core open U have OPEN
preimages in the actual two-complex-dimensional analytic
central node Ω, via the exact same sewn-point overlap theorem. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusCore_nodePreimage_isOpen
    (U : Set P.ExtendedMinusCore) (hU : IsOpen U) :
    IsOpen {zw : P.CentralNodeLocal |
      P.centralLocalIntoExtended zw ∈
        P.extendedMinusCoreIntoTotal '' U} := by
  rw [P.extendedMinusCore_nodePreimage_eq U]
  have hDomain : IsOpen P.nodeMinusCoreDomain :=
    P.nodeMinusCoreDomain_isOpen
  have hSlice : IsOpen
      (P.nodeMinusCoreCoordinates ⁻¹' U :
        Set {zw : P.CentralNodeLocal // zw ∈ P.nodeMinusCoreDomain}) :=
    hU.preimage P.nodeMinusCoreCoordinates_continuous
  exact hDomain.isOpenEmbedding_subtypeVal.isOpenMap _ hSlice

/-- Slice an original full-disk negative curve-core subset
at EXACTLY t=0, retaining the SAME old projective-curve
fixed open exterior points rather than a new model fibre. -/
def OriginalFixedTwoCurvePlumbing.extendedMinusCore_centralSlice
    (U : Set P.ExtendedMinusCore) :
    Set {p : ComplexRationalPoint P.minus.C σ //
      p ∈ P.minus.originalExteriorOpen} :=
  {p | (P.fullZero,p) ∈ U}

/-- For any OPEN original negative full-disk core set U,
its TRUE original fixed exterior slice at t=0 is OPEN
in the unchanged original compact-curve exterior topology. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusCore_centralSlice_isOpen
    (U : Set P.ExtendedMinusCore) (hU : IsOpen U) :
    IsOpen (P.extendedMinusCore_centralSlice U) :=
  hU.preimage (continuous_const.prodMk continuous_id)

/-- EXACT original central marked-Quot preimage of the
arbitrary negative FULL-DISK core image U. The only original
central points in that image are the old negative fixed exterior
points at true complex t=0 in the actual slice of U. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusCore_centralPreimage_eq
    (U : Set P.ExtendedMinusCore) :
    {c : P.CentralPoints | Sum.inr c ∈
      P.extendedMinusCoreIntoTotal '' U} =
      P.centralMinus ''
        (Subtype.val '' P.extendedMinusCore_centralSlice U) := by
  ext c
  constructor
  · rintro ⟨x,hx,hEq⟩
    have hParam := congrArg P.extendedParameter hEq
    rw [P.extendedMinusCore_parameter] at hParam
    have h0 : x.1.val = 0 := hParam
    have hx0 : x.1 = P.fullZero := Subtype.ext h0
    have hValue :
        P.extendedMinusCoreIntoTotal x =
          Sum.inr (P.centralMinus x.2.val) := by
      unfold OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal
      simp only [dif_neg (by simpa only [h0])]
    rw [hValue] at hEq
    have hc : P.centralMinus x.2.val = c :=
      Sum.inr.inj hEq
    refine ⟨x.2.val,?_,hc⟩
    exact ⟨x.2,by
      change (P.fullZero,x.2) ∈ U
      rw [← hx0]
      exact hx,rfl⟩
  · rintro ⟨p,⟨x,hx,hp⟩,hClass⟩
    have hxVal : x.val = p := hp
    refine ⟨(P.fullZero,x),hx,?_⟩
    rw [P.extendedMinusCore_zero]
    exact congrArg Sum.inr
      (by rw [hxVal]; exact hClass)

/-- MAIN CENTRAL-QUOTIENT repaired-topology source test:
the arbitrary OPEN original minus full-disk exterior image
has an OPEN preimage in the ORIGINAL central compact-curve
marked Quot, by exact original marked-center avoidance. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusCore_centralPreimage_isOpen
    (U : Set P.ExtendedMinusCore) (hU : IsOpen U) :
    IsOpen {c : P.CentralPoints | Sum.inr c ∈
      P.extendedMinusCoreIntoTotal '' U} := by
  rw [P.extendedMinusCore_centralPreimage_eq U]
  exact P.centralMinus_fixedExterior_openImage
    (P.extendedMinusCore_centralSlice U)
    (P.extendedMinusCore_centralSlice_isOpen U hU)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
