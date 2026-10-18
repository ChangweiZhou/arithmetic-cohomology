module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedFixedCoreSource
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralMarkedNeighborhoodOpen
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedTopology
public import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit false

/-!
# AN AUDIT OF WHY THE ORIGINAL THREE-SOURCE CENTRAL TOPOLOGY NEEDED REPAIR

A mathematical mistake would be to prove the original FULL-DISK
fixed-curve exterior maps continuous in the old three-source
`extendedTotalTopology` by treating a family of independent
t!=0 and t=0 point maps as continuous by separate restrictions.

The old final topology was coinduced from ONLY
  old noncentral family ⊔ original central marked Quot ⊔ local Ω.
Away from the original marked Ω neighborhood, it permitted open
sets supported SOLELY on the central original curve, with no
nonzero-t original curve points. Such sets cannot be neighborhoods
of the same fixed curve point for a continuous relative family.

This file proves the exact obstruction WITHOUT presuming a
nonempty complement to the node disk, which is a separate
geometric assertion about the original marked chart size:

For ANY open U of the original central marked Quot DISJOINT from
its genuine marked-node neighborhood, the set
     (centralIntoExtended '' U)
is OPEN in the former `extendedTotalTopology`: its preimages
under the three old gluing sources are respectively
empty, U, empty. This follows from actual old-curve central
Quot equality and the previously proved local Ω image description.

For each genuine original FULL-DISK positive/negative fixed
exterior map, the preimage of this central-only open set is
EXACTLY
  { (t,p) : t=0 AND centralPlus/Minus(p) ∈ U }.
It has NO nonzero-t point even though its t=0 points are
genuine original exterior points.

Thus the previous three-source final topology contains
precisely the wrong central-only open neighborhoods whenever
the specified original exterior and central complement intersect.
This is why the corrected five-source topology MUST use both
whole-disk original fixed exterior families as input and why
source proofs built for the old topology CANNOT simply be
rebranded as proofs about the corrected topology.

This audit does not claim an unconditional counterexample
without proving that original compact curve points actually
lie outside the full marked node disk, nor does it infer a
continuity theorem from a set-valued gluing description.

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

local instance legacyCentralAuditPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance legacyCentralAuditMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance legacyCentralAuditOldTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology
local instance legacyCentralAuditCentralTopology :
    TopologicalSpace P.CentralPoints := P.centralTopology

/-- OLD THREE-SOURCE TOPOLOGY DEFECT: any old central Quot
open U avoiding the whole true ORIGINAL marked node chart
is a CENTRAL-ONLY OPEN set in the old global topology.
This is because the local Ω image has no point of U. -/
theorem OriginalFixedTwoCurvePlumbing.legacy_centralOnly_isOpen
    (U : Set P.CentralPoints) (hU : IsOpen U)
    (hDis : Disjoint U P.centralMarkedNodeNeighborhood) :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopology
    IsOpen (P.centralIntoExtended '' U) := by
  letI : TopologicalSpace P.ExtendedRaw := P.extendedRawTopology
  letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopology
  apply (isOpen_coinduced).mpr
  rw [isOpen_sum_iff]
  constructor
  · have hEmpty :
        {x : P.TotalPoints | Sum.inl x ∈
          P.centralIntoExtended '' U} = ∅ := by
      ext x
      constructor
      · rintro ⟨c,hc,hEq⟩
        exact False.elim (Sum.inr_ne_inl hEq)
      · intro h
        exact (Set.not_mem_empty x h).elim
    change IsOpen {x : P.TotalPoints |
      Sum.inl x ∈ P.centralIntoExtended '' U}
    rw [hEmpty]
    exact isOpen_empty
  · rw [isOpen_sum_iff]
    constructor
    · have hEq :
          {c : P.CentralPoints | Sum.inr c ∈
            P.centralIntoExtended '' U} = U := by
        ext c
        constructor
        · rintro ⟨d,hd,hEq⟩
          have hdc : d = c := Sum.inr.inj hEq
          simpa only [hdc] using hd
        · intro hc
          exact ⟨c,hc,rfl⟩
      change IsOpen {c : P.CentralPoints |
        Sum.inr c ∈ P.centralIntoExtended '' U}
      rw [hEq]
      exact hU
    · have hEmpty :
          {zw : P.CentralNodeLocal |
             P.centralLocalIntoExtended zw ∈
               P.centralIntoExtended '' U} = ∅ := by
        ext zw
        constructor
        · rintro ⟨c,hc,hEq⟩
          have hNode : c ∈
              P.centralMarkedNodeNeighborhood :=
            (P.central_mem_centralLocalImage_iff c).mp ⟨zw,hEq⟩
          exact False.elim ((Set.disjoint_left.mp hDis) hc hNode)
        · intro h
          exact (Set.not_mem_empty zw h).elim
      change IsOpen {zw : P.CentralNodeLocal |
        P.centralLocalIntoExtended zw ∈
          P.centralIntoExtended '' U}
      rw [hEmpty]
      exact isOpen_empty

/-- EXACT old-topology positive-core central-only preimage:
no original t!=0 core point is included, even though the
same unchanged original curve point appears at t=0. -/
theorem OriginalFixedTwoCurvePlumbing.legacy_plusCore_centralOnly_preimage
    (U : Set P.CentralPoints) :
    {x : P.ExtendedPlusCore |
      P.extendedPlusCoreIntoTotal x ∈ P.centralIntoExtended '' U} =
    {x : P.ExtendedPlusCore |
      x.1.val = 0 ∧ P.centralPlus x.2.val ∈ U} := by
  ext x
  constructor
  · rintro ⟨c,hc,hEq⟩
    have hTime := congrArg P.extendedParameter hEq
    rw [P.extendedPlusCore_parameter] at hTime
    have hz : x.1.val = 0 := hTime
    have hCore :
        P.extendedPlusCoreIntoTotal x =
        Sum.inr (P.centralPlus x.2.val) := by
      unfold OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal
      simp only [dif_neg (by simpa only [hz])]
    rw [hCore] at hEq
    have hcc : P.centralPlus x.2.val = c := Sum.inr.inj hEq
    exact ⟨hz,by rw [hcc]; exact hc⟩
  · rintro ⟨hz,hp⟩
    refine ⟨P.centralPlus x.2.val,hp,?_⟩
    unfold OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal
    simp only [dif_neg (by simpa only [hz])]

/-- The SAME exact central-only preimage defect for the
other ORIGINAL unpunctured negative curve core product. -/
theorem OriginalFixedTwoCurvePlumbing.legacy_minusCore_centralOnly_preimage
    (U : Set P.CentralPoints) :
    {x : P.ExtendedMinusCore |
      P.extendedMinusCoreIntoTotal x ∈ P.centralIntoExtended '' U} =
    {x : P.ExtendedMinusCore |
      x.1.val = 0 ∧ P.centralMinus x.2.val ∈ U} := by
  ext x
  constructor
  · rintro ⟨c,hc,hEq⟩
    have hTime := congrArg P.extendedParameter hEq
    rw [P.extendedMinusCore_parameter] at hTime
    have hz : x.1.val = 0 := hTime
    have hCore :
        P.extendedMinusCoreIntoTotal x =
        Sum.inr (P.centralMinus x.2.val) := by
      unfold OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal
      simp only [dif_neg (by simpa only [hz])]
    rw [hCore] at hEq
    have hcc : P.centralMinus x.2.val = c := Sum.inr.inj hEq
    exact ⟨hz,by rw [hcc]; exact hc⟩
  · rintro ⟨hz,hp⟩
    refine ⟨P.centralMinus x.2.val,hp,?_⟩
    unfold OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal
    simp only [dif_neg (by simpa only [hz])]

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
