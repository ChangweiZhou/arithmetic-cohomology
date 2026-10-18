module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralMarkedNeighborhoodOpen
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedLocalInjective
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNoncentralOldFamily
public import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit false

/-!
# THE ENTIRE ACTUAL zw=t LOCAL SMOOTHING IS AN OPEN NEIGHBORHOOD OF THE CENTRAL NODE

The previous original-geometry source proved:
- an ACTUAL injective local (z,w) attachment into the
  SAME noncentral original sewn family plus the old central
  marked-point Quot, with complex parameter t=zw;
- ONE unpunctured total gluing topology coinduced from the
  old noncentral family, central Quot and local analytic
  zw=t model, with continuous local attachment;
- on t≠0, the local model image is EXACTLY the already
  constructed original JOINT-NECK open subset of the old
  noncentral sewn family;
- on t=0, the local model axes map to the ORIGINAL marked
  disks of the TWO old full compact projective curves.
  Their union is OPEN in the actual central Quot, by a
  direct original-curve saturation proof.

We now identify the whole image of the actual local
node model in the extended family:

  range(centralLocalIntoExtended)
    = oldIntoExtended '' range(jointNeckPoint)
        ∪ centralIntoExtended '' originalMarkedNodeNeighborhood.

This is a set identity on the true ORIGINAL old and
central geometric carriers, not an equality of model
annuli.

By the coinduced FINAL topology's universal property,
to prove this full image OPEN in the extended total
family it suffices to check its preimage in THREE
raw topological summands:
(1) old noncentral family: the already proved
    original joint sewn neck open subset;
(2) old central full-curve marked Quot: the already
    proved original marked-disk neighborhood OPEN;
(3) local analytic zw=t model: the entire domain.

All three preimages are OPEN, hence the ACTUAL
complex-analytic local node MODEL HAS OPEN IMAGE
in the new one-piece unpunctured topology. Its
map is independently continuous and injective.

This establishes the correct OPEN NEIGHBORHOOD
of the central marked node. It does NOT yet prove
the map is OPEN ON ARBITRARY SMALLER LOCAL SUBSETS,
so a continuous inverse / `IsOpenEmbedding` and the
global structure-sheaf gluing remain separate next
geometric leaves. A continuous injective map with
open overall range need NOT be a topological embedding.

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

local instance openExtendedOldTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology
local instance openExtendedCentralTopology :
    TopologicalSpace P.CentralPoints := P.centralTopology

/-- The exact set of actual original extended points
covered by the new node-local chart (t=zw). -/
def OriginalFixedTwoCurvePlumbing.centralLocalImage :
    Set P.ExtendedPoints :=
  Set.range P.centralLocalIntoExtended

/-- On the original noncentral summand, the new central
local model image is PRECISELY the OLD original
jointNeckPoint image, with no new noncentral points. -/
theorem OriginalFixedTwoCurvePlumbing.old_mem_centralLocalImage_iff
    (x : P.TotalPoints) :
    Sum.inl x ∈ P.centralLocalImage ↔
      x ∈ Set.range P.jointNeckPoint := by
  constructor
  · rintro ⟨zw,hEq⟩
    by_cases ht : P.centralNodeParameter zw = 0
    · have hZero :
          P.centralLocalIntoExtended zw =
            Sum.inr
              (P.centralZeroIntoOriginal ⟨zw,ht⟩) :=
        P.centralLocal_zero_eq ⟨zw,ht⟩
      rw [hZero] at hEq
      exact False.elim (Sum.inr_ne_inl hEq)
    · rw [P.centralLocalIntoExtended_nonzero zw ht] at hEq
      have hx : P.centralNoncentralIntoOld
          ⟨zw.val,zw.property,ht⟩ = x :=
        Sum.inl.inj hEq
      rw [← P.centralNoncentralIntoOld_range]
      exact ⟨⟨zw.val,zw.property,ht⟩,hx⟩
  · intro hx
    rw [← P.centralNoncentralIntoOld_range] at hx
    obtain ⟨z,hz⟩ := hx
    let zw : P.CentralNodeLocal := ⟨z.val,z.property.1⟩
    refine ⟨zw,?_⟩
    rw [P.centralLocalIntoExtended_nonzero zw z.property.2]
    exact congrArg Sum.inl hz

/-- On the t=0 ORIGINAL central summand, the new node-local
analytic chart's image is EXACTLY the union of the two
unchanged original projective marked coordinate disks,
not an independent abstract central nodal neighborhood. -/
theorem OriginalFixedTwoCurvePlumbing.central_mem_centralLocalImage_iff
    (y : P.CentralPoints) :
    Sum.inr y ∈ P.centralLocalImage ↔
      y ∈ P.centralMarkedNodeNeighborhood := by
  constructor
  · rintro ⟨zw,hEq⟩
    by_cases ht : P.centralNodeParameter zw = 0
    · by_cases hw : zw.val.2 = 0
      · rw [P.centralLocalIntoExtended_plusAxis zw hw] at hEq
        have hPlus :
            P.centralPlusBranchToOriginal
              ⟨zw.val.1,zw.property.1⟩ = y :=
          Sum.inr.inj hEq
        apply Or.inl
        refine ⟨P.plus.originalChart.symm zw.val.1,?_,hPlus⟩
        refine ⟨zw.val.1,?_,rfl⟩
        change ‖zw.val.1‖ < Real.exp P.plus.b
        exact zw.property.1
      · have hz : zw.val.1 = 0 := by
          have hMul : zw.val.1*zw.val.2=0 := ht
          exact (mul_eq_zero.mp hMul).resolve_right hw
        rw [P.centralLocalIntoExtended_minusAxis zw hz hw] at hEq
        have hMinus :
            P.centralMinusBranchToOriginal
              ⟨zw.val.2,zw.property.2.1⟩ = y :=
          Sum.inr.inj hEq
        apply Or.inr
        refine ⟨P.minus.originalChart.symm zw.val.2,?_,hMinus⟩
        refine ⟨zw.val.2,?_,rfl⟩
        change ‖zw.val.2‖ < Real.exp P.minus.b
        exact zw.property.2.1
    · rw [P.centralLocalIntoExtended_nonzero zw ht] at hEq
      exact False.elim (Sum.inl_ne_inr hEq)
  · intro hy
    rcases hy with ⟨p,⟨z,hz,hChart⟩,hy⟩ |
      ⟨q,⟨w,hw,hChart⟩,hy⟩
    · let zz : P.CentralNodeLocal :=
        ⟨(z,0),by
          refine ⟨?_,?_,?_⟩
          · simpa only [Metric.mem_ball,dist_zero_right] using hz
          · simp [Real.exp_pos]
          · simp [Real.exp_pos,pow_pos]⟩
      refine ⟨zz,?_⟩
      rw [P.centralLocalIntoExtended_plusAxis zz rfl]
      change Sum.inr
        (P.centralPlus (P.plus.originalChart.symm z)) =
        Sum.inr y
      rw [← hChart]
      exact congrArg Sum.inr hy
    · let zz : P.CentralNodeLocal :=
        ⟨(0,w),by
          refine ⟨?_,?_,?_⟩
          · simp [Real.exp_pos]
          · simpa only [Metric.mem_ball,dist_zero_right] using hw
          · simp [Real.exp_pos,pow_pos]⟩
      by_cases hw0 : w = 0
      · have hMap :
          P.centralLocalIntoExtended zz =
            Sum.inr P.centralNode := by
          have hZZ : zz = ⟨(0,0),P.centralNodeLocal_origin⟩ := by
            apply Subtype.ext
            exact Prod.ext rfl hw0
          rw [hZZ]
          exact P.centralLocal_origin_is_old_node
        refine ⟨zz,?_⟩
        rw [hMap,← hChart,hw0,
          P.originalMinusMarked_symm_zero]
        exact congrArg Sum.inr
          (P.central_marked_equal.trans hy)
      · refine ⟨zz,?_⟩
        rw [P.centralLocalIntoExtended_minusAxis zz rfl hw0]
        change Sum.inr
          (P.centralMinus (P.minus.originalChart.symm w)) =
          Sum.inr y
        rw [← hChart]
        exact congrArg Sum.inr hy

/-- The complete central analytic model image in the
unpunctured original extended family is exactly the
union of the OLD noncentral sewn JOINT neck and the
OLD central original marked-disk open neighborhood. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalImage_eq_old_union_node :
    P.centralLocalImage =
      (P.oldIntoExtended '' Set.range P.jointNeckPoint) ∪
        (P.centralIntoExtended ''
          P.centralMarkedNodeNeighborhood) := by
  ext y
  cases y with
  | inl x =>
    simp only [Set.mem_union,Set.mem_image,
      OriginalFixedTwoCurvePlumbing.oldIntoExtended,
      OriginalFixedTwoCurvePlumbing.centralIntoExtended]
    simpa only [false_or,exists_eq_right] using
      P.old_mem_centralLocalImage_iff x
  | inr x =>
    simp only [Set.mem_union,Set.mem_image,
      OriginalFixedTwoCurvePlumbing.oldIntoExtended,
      OriginalFixedTwoCurvePlumbing.centralIntoExtended]
    simpa only [or_false,exists_eq_right] using
      P.central_mem_centralLocalImage_iff x

/-- MAIN real extended original-family NODE NEIGHBORHOOD:
the image of the actual local zw=t model is OPEN
in the ONE FINAL extended total-family topology.

Preimages of the set along the genuine raw gluing
projection are:
  old: actual original joint-neck OPEN set;
  central: actual original two-marked-disk Quot OPEN set;
  local: the entire zw=t model.
No arbitrary quotient-map openness is assumed.

The local map was independently proved CONTINUOUS
and INJECTIVE; the stronger `IsOpenEmbedding`
requires showing images of arbitrary local opens
are open and remains a subsequent theorem. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalImage_isOpen :
    letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopology
    IsOpen P.centralLocalImage := by
  letI : TopologicalSpace P.ExtendedRaw := P.extendedRawTopology
  letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopology
  apply (isOpen_coinduced).mpr
  rw [isOpen_sum_iff]
  constructor
  · change IsOpen
      {x : P.TotalPoints | Sum.inl x ∈ P.centralLocalImage}
    have hEq :
        {x : P.TotalPoints | Sum.inl x ∈ P.centralLocalImage} =
          Set.range P.jointNeckPoint := by
      ext x
      exact P.old_mem_centralLocalImage_iff x
    rw [hEq]
    exact P.jointNeckPoint_range_isOpen
  · rw [isOpen_sum_iff]
    constructor
    · change IsOpen
        {y : P.CentralPoints | Sum.inr y ∈ P.centralLocalImage}
      have hEq :
          {y : P.CentralPoints | Sum.inr y ∈ P.centralLocalImage} =
            P.centralMarkedNodeNeighborhood := by
        ext y
        exact P.central_mem_centralLocalImage_iff y
      rw [hEq]
      exact P.centralMarkedNodeNeighborhood_isOpen
    · change IsOpen
        {zw : P.CentralNodeLocal |
          P.centralLocalIntoExtended zw ∈ P.centralLocalImage}
      have hFull :
          {zw : P.CentralNodeLocal |
            P.centralLocalIntoExtended zw ∈ P.centralLocalImage} =
            Set.univ := by
        ext zw
        exact iff_true_intro ⟨zw,rfl⟩
      rw [hFull]
      exact isOpen_univ

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
