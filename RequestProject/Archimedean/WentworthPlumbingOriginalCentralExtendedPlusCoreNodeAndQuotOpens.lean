module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodePlusCoreOverlapIff
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralFixedExteriorQuotOpens
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralTopologyWithCores

set_option autoImplicit false

/-!
# POSITIVE ORIGINAL FULL-DISK CORE: arbitrary-open NODE and CENTRAL QUOT tests

The corrected five-source topology on the original unpunctured
family must not merely assume the old fixed original plus exterior
is an open subset of the total family: it must test every actual
positive full-core OPEN subset U against the TRUE node smoothing
and the old central marked quotient.

The prior source has the COMPLETE SAME-POINT equation for the
actual old positive core/real node model:
  extendedPlusCoreIntoTotal(x)=centralLocalIntoExtended(z,w)
    iff |z|>R0 and x=(zw,oldPlusMarkedChart.symm z).
This statement includes ALL noncentral and central points.

Thus the preimage of `extendedPlusCoreIntoTotal '' U`
along the local Ω attachment is LITERALLY the image,
under the OPEN subtype inclusion Ω_plus↪Ω, of
  nodePlusCoreCoordinates⁻¹(U).
The node-to-core original coordinate map is jointly continuous
on its TRUE Ω_plus domain |z|>R0. Therefore this preimage is OPEN
in Ω for arbitrary open U, with no assumed quotient openness.

On the original central Quot, every full-disk plus core image
point necessarily has t=0, hence has the unchanged original
plus projective-curve point at t=0. Its central preimage is
exactly the centralPlus image of the open slice of U at the
TRUE complex zero parameter. The preceding original
fixed-exterior central-Quot saturation source proved this
central image open, since none of its points is a marked center.

These two genuinely original mathematical preimage tests are
needed before the positive full-disk core is an open embedding.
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

local instance plusQuotSourceCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance plusQuotOtherCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance plusQuotCentralTopology :
    TopologicalSpace P.CentralPoints := P.centralTopology

/-- For arbitrary positive ORIGINAL full-disk core subset U,
the preimage under the TRUE local analytic zw=t node attachment
is EXACTLY the continuous original core-coordinate pullback
on Ω_plus with real |z|>R0, and is empty outside Ω_plus. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCore_nodePreimage_eq
    (U : Set P.ExtendedPlusCore) :
    {zw : P.CentralNodeLocal |
      P.centralLocalIntoExtended zw ∈
        P.extendedPlusCoreIntoTotal '' U} =
    Subtype.val ''
      (P.nodePlusCoreCoordinates ⁻¹' U :
        Set {zw : P.CentralNodeLocal // zw ∈ P.nodePlusCoreDomain}) := by
  ext zw
  constructor
  · rintro ⟨x,hx,hSame⟩
    obtain ⟨hR,hxEq⟩ :=
      (P.extendedPlusNode_overlap_iff x zw).mp hSame
    refine ⟨⟨zw,hR⟩,?_,rfl⟩
    exact hxEq ▸ hx
  · rintro ⟨v,hU,hVal⟩
    have hv : v.val = zw := hVal
    subst zw
    exact ⟨P.nodePlusCoreCoordinates v,hU,
      P.nodePlusCore_actualSameSewnPoint v⟩

/-- MAIN repaired-topology POSITIVE NODE-source open test:
images of arbitrary original positive core open U have OPEN
preimages in the actual two-complex-dimensional analytic
central node Ω, via the exact same sewn-point overlap theorem. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCore_nodePreimage_isOpen
    (U : Set P.ExtendedPlusCore) (hU : IsOpen U) :
    IsOpen {zw : P.CentralNodeLocal |
      P.centralLocalIntoExtended zw ∈
        P.extendedPlusCoreIntoTotal '' U} := by
  rw [P.extendedPlusCore_nodePreimage_eq U]
  have hDomain : IsOpen P.nodePlusCoreDomain :=
    P.nodePlusCoreDomain_isOpen
  have hSlice : IsOpen
      (P.nodePlusCoreCoordinates ⁻¹' U :
        Set {zw : P.CentralNodeLocal // zw ∈ P.nodePlusCoreDomain}) :=
    hU.preimage P.nodePlusCoreCoordinates_continuous
  exact hDomain.isOpenEmbedding_subtypeVal.isOpenMap _ hSlice

/-- Slice an original full-disk positive curve-core subset
at EXACTLY t=0, retaining the SAME old projective-curve
fixed open exterior points rather than a new model fibre. -/
def OriginalFixedTwoCurvePlumbing.extendedPlusCore_centralSlice
    (U : Set P.ExtendedPlusCore) :
    Set {p : ComplexRationalPoint P.plus.C σ //
      p ∈ P.plus.originalExteriorOpen} :=
  {p | (P.fullZero,p) ∈ U}

/-- For any OPEN original positive full-disk core set U,
its TRUE original fixed exterior slice at t=0 is OPEN
in the unchanged original compact-curve exterior topology. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCore_centralSlice_isOpen
    (U : Set P.ExtendedPlusCore) (hU : IsOpen U) :
    IsOpen (P.extendedPlusCore_centralSlice U) :=
  hU.preimage (continuous_const.prodMk continuous_id)

/-- EXACT original central marked-Quot preimage of the
arbitrary positive FULL-DISK core image U. The only original
central points in that image are the old positive fixed exterior
points at true complex t=0 in the actual slice of U. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCore_centralPreimage_eq
    (U : Set P.ExtendedPlusCore) :
    {c : P.CentralPoints | Sum.inr c ∈
      P.extendedPlusCoreIntoTotal '' U} =
      P.centralPlus ''
        (Subtype.val '' P.extendedPlusCore_centralSlice U) := by
  ext c
  constructor
  · rintro ⟨x,hx,hEq⟩
    have hParam := congrArg P.extendedParameter hEq
    rw [P.extendedPlusCore_parameter] at hParam
    have h0 : x.1.val = 0 := hParam
    have hx0 : x.1 = P.fullZero := Subtype.ext h0
    have hValue :
        P.extendedPlusCoreIntoTotal x =
          Sum.inr (P.centralPlus x.2.val) := by
      unfold OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal
      simp only [dif_neg (by simpa only [h0])]
    rw [hValue] at hEq
    have hc : P.centralPlus x.2.val = c :=
      Sum.inr.inj hEq
    refine ⟨x.2.val,?_,hc⟩
    exact ⟨x.2,by
      change (P.fullZero,x.2) ∈ U
      rw [← hx0]
      exact hx,rfl⟩
  · rintro ⟨p,⟨x,hx,hp⟩,hClass⟩
    have hxVal : x.val = p := hp
    refine ⟨(P.fullZero,x),hx,?_⟩
    rw [P.extendedPlusCore_zero]
    exact congrArg Sum.inr
      (by rw [hxVal]; exact hClass)

/-- MAIN CENTRAL-QUOTIENT repaired-topology source test:
the arbitrary OPEN original plus full-disk exterior image
has an OPEN preimage in the ORIGINAL central compact-curve
marked Quot, by exact original marked-center avoidance. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCore_centralPreimage_isOpen
    (U : Set P.ExtendedPlusCore) (hU : IsOpen U) :
    IsOpen {c : P.CentralPoints | Sum.inr c ∈
      P.extendedPlusCoreIntoTotal '' U} := by
  rw [P.extendedPlusCore_centralPreimage_eq U]
  exact P.centralPlus_fixedExterior_openImage
    (P.extendedPlusCore_centralSlice U)
    (P.extendedPlusCore_centralSlice_isOpen U hU)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
