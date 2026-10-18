module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralArbitraryAxisSlicesOpen
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedCarrier

set_option autoImplicit false

/-!
# EXACT t=0 IMAGE of ANY OPEN local node subset is its ORIGINAL marked-axis slice

The previous source proves that for arbitrary open W⊂Ω,
the old marked projective-curve plus/minus axis slices
produce a genuine OPEN subset of the SAME old central
Quot, with no special case except the original marked
node itself.

It remains necessary to show this is not merely some
related central neighborhood, but EXACTLY the t=0
part of the IMAGE of the actual previously defined
`centralLocalIntoExtended : Ω -> ExtendedPoints`.

We establish that equality directly for EVERY W⊂Ω.
At t=0, either w=0, giving the ACTUAL original
marked-plus inverse-chart point at z, or z=0,
giving the ACTUAL old marked-minus inverse-chart
point at w. At the shared origin both branches
have the SAME ORIGINAL central marked-node quotient
class; a separate "minus-axis at w=0" lemma
ensures the chosen positive representative in
`centralLocalIntoExtended` does not change that fact.

Consequently the preimage in the REAL original
central compact Quot of `centralLocalIntoExtended '' W`
is EXACTLY the already proved OPEN saturated union
of old marked curve axis slices. This identification,
not a general quotient open-map assumption, is the
central gate to arbitrary relative-node chart
openness in the extended sewing total topology.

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

/-- The REAL original central-minus axis coordinate w
always maps to the true old negative marked-curve branch,
INCLUDING w=0. The existing piecewise node attachment
chooses the plus branch at the origin, but that is the
same OLD marked-node quotient point on both branches. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended_minusAxis_all
    (zw : P.CentralNodeLocal)
    (hz : zw.val.1 = 0) :
    P.centralLocalIntoExtended zw =
      Sum.inr (P.centralMinusBranchToOriginal
        ⟨zw.val.2,zw.property.2.1⟩) := by
  by_cases hw : zw.val.2 = 0
  · have hAtOrigin :
        zw = ⟨(0,0),P.centralNodeLocal_origin⟩ := by
      apply Subtype.ext
      exact Prod.ext hz hw
    rw [hAtOrigin,P.centralLocal_origin_is_old_node]
    exact congrArg Sum.inr P.centralMinusBranch_zero_node.symm
  · exact P.centralLocalIntoExtended_minusAxis zw hz hw

/-- Arbitrary local subset W of the TRUE analytic
two-complex-dimensional node coordinate region.
This is the exact set of central original point
classes occurring in the REAL local attachment image
over t=0, not a chosen abstract node neighborhood. -/
def OriginalFixedTwoCurvePlumbing.centralLocalZeroImage
    (W : Set (ℂ × ℂ)) : Set P.CentralPoints :=
  {c | ∃ zw : P.CentralNodeLocal,
    zw.val ∈ W ∧
    P.centralNodeParameter zw = 0 ∧
    P.centralLocalIntoExtended zw = Sum.inr c}

/-- MAIN EXACT IDENTIFICATION, FOR EVERY W⊂Ω:
the t=0 point-set image of the genuine local smoothing
equals the union of the ACTUAL positive and negative
old marked-curve axis slices in the REAL original
central quotient. The condition W⊂Ω ensures
every coordinate gives a genuine local node point. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalZeroImage_eq_axisQuotSlice
    (W : Set (ℂ × ℂ)) (hSub : W ⊆ P.centralNodeLocalSet) :
    P.centralLocalZeroImage W =
      P.centralOriginalAxisQuotSlice W := by
  ext c
  constructor
  · rintro ⟨zw,hW,hZero,hEq⟩
    by_cases hw : zw.val.2 = 0
    · have hPlus :
          P.centralPlusBranchToOriginal
            ⟨zw.val.1,zw.property.1⟩ = c := by
        rw [P.centralLocalIntoExtended_plusAxis zw hw] at hEq
        exact Sum.inr.inj hEq
      apply Or.inl
      refine ⟨P.plus.originalChart.symm zw.val.1,?_,hPlus⟩
      exact ⟨zw.val.1,hW,rfl⟩
    · have hz : zw.val.1 = 0 := by
        have hProd : zw.val.1*zw.val.2=0 := hZero
        exact (mul_eq_zero.mp hProd).resolve_right hw
      have hMinus :
          P.centralMinusBranchToOriginal
            ⟨zw.val.2,zw.property.2.1⟩ = c := by
        rw [P.centralLocalIntoExtended_minusAxis_all zw hz] at hEq
        exact Sum.inr.inj hEq
      apply Or.inr
      refine ⟨P.minus.originalChart.symm zw.val.2,?_,hMinus⟩
      exact ⟨zw.val.2,by simpa only [hz] using hW,rfl⟩
  · intro hc
    rcases hc with ⟨p,⟨z,hz,hp⟩,hpClass⟩ |
      ⟨q,⟨w,hw,hq⟩,hqClass⟩
    · let zw : P.CentralNodeLocal :=
        ⟨(z,0),hSub hz⟩
      refine ⟨zw,hz,?_,?_⟩
      · rfl
      · rw [P.centralLocalIntoExtended_plusAxis zw rfl]
        change Sum.inr
          (P.centralPlus (P.plus.originalChart.symm z)) =
            Sum.inr c
        rw [hp]
        exact congrArg Sum.inr hpClass
    · let zw : P.CentralNodeLocal :=
        ⟨(0,w),hSub hw⟩
      refine ⟨zw,hw,?_,?_⟩
      · rfl
      · rw [P.centralLocalIntoExtended_minusAxis_all zw rfl]
        change Sum.inr
          (P.centralMinus (P.minus.originalChart.symm w)) =
            Sum.inr c
        rw [hq]
        exact congrArg Sum.inr hqClass

/-- For an actual local coordinate subset U, and any
ambient W whose subtype restriction is U, the ORIGINAL
central Quot membership in the local attachment image
equals membership in the central old-axis slice. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalSubset_central_preimage
    (W : Set (ℂ × ℂ)) (hSub : W ⊆ P.centralNodeLocalSet)
    (c : P.CentralPoints) :
    Sum.inr c ∈
        P.centralLocalIntoExtended ''
          {zw : P.CentralNodeLocal | zw.val ∈ W} ↔
      c ∈ P.centralOriginalAxisQuotSlice W := by
  rw [← P.centralLocalZeroImage_eq_axisQuotSlice W hSub]
  constructor
  · rintro ⟨zw,hW,hEq⟩
    have hZero : P.centralNodeParameter zw = 0 := by
      by_contra hn
      rw [P.centralLocalIntoExtended_nonzero zw hn] at hEq
      exact Sum.inl_ne_inr hEq
    exact ⟨zw,hW,hZero,hEq⟩
  · rintro ⟨zw,hW,hZero,hEq⟩
    exact ⟨zw,hW,hEq⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
