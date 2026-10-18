module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNoncentralOldFamily
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralAxesMarkedAttachment
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralMarkedNodeTopology

set_option autoImplicit false

/-!
# ONE ACTUAL ORIGINAL EXTENDED POINT CARRIER INCLUDING t=0 AND THE OLD t≠0 FAMILY

The preceding two sources completed the exact local comparison:
- for t≠0, the new (z,w), t=zw node smoothing model
  is identified, by an ACTUAL open embedding, with the
  already constructed genuine original sewn noncentral
  compact projective-curve family;
- for t=0, its two original coordinate axes attach
  injectively to the EXISTING central point quotient of
  the TWO FULL old projective compact curves and intersect
  there only at the SAME two marked original centers.

Here we combine those two ATTACHMENTS on ONE real point
carrier without postulating a topology or holomorphic
structure. The extended total points are
  (old noncentral original sewn total points)
    ⊕ (the original marked-node central quotient).

The original relative family parameter on that carrier
is the SAME complex t on the noncentral component and
EXACTLY zero on the central component.

A local model point (z,w) with zw=t now has a LITERAL
attachment map to this total carrier:
- if t!=0, it is precisely the old original sewn
  neck-point (t,z) with w=t/z;
- if t=0 and w=0, it is the original central plus
  marked-curve branch at coordinate z;
- if t=0 and w!=0, it is the original central minus
  marked-curve branch at coordinate w.

At (0,0) both original branch maps represent EXACTLY the
SAME original central marked-node Quot point; our
piecewise definition chooses the plus representation
only to avoid duplicate function values.

The parameter of EVERY attached local model point is
proved LITERALLY zw, including at the central node.
This is the first global SET-LEVEL t=0 extension to
the genuine original noncentral family.

The next proof gates are:
1. local attachment injectivity and topological gluing;
2. the local model must form an OPEN analytic chart
   across the central node in one final total topology;
3. compatibility with unchanged original projective core
   charts, including the t=0 axes;
4. properness/flatness of the extended family over t=0.
None is inferred merely from this definition.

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

/-- The true noncentral original sewn family plus the
ACTUAL original central point quotient from TWO UN-CUT
original compact projective curves. No extra arbitrary
copy of either original central component is created. -/
abbrev OriginalFixedTwoCurvePlumbing.ExtendedPoints :=
  P.TotalPoints ⊕ P.CentralPoints

/-- The original sewn TOTAL family parameter extended
to the real original t=0 marked-node quotient component. -/
def OriginalFixedTwoCurvePlumbing.extendedParameter :
    P.ExtendedPoints → ℂ
  | .inl x => P.parameterProjection x
  | .inr _ => 0

/-- Actual inclusion of the PREVIOUS original noncentral
sewn family without changing any real curve point or
the original complex parameter. -/
def OriginalFixedTwoCurvePlumbing.oldIntoExtended :
    P.TotalPoints → P.ExtendedPoints :=
  Sum.inl

/-- Actual inclusion of the PREVIOUS central original
marked-point quotient, without any new identifications. -/
def OriginalFixedTwoCurvePlumbing.centralIntoExtended :
    P.CentralPoints → P.ExtendedPoints :=
  Sum.inr

/-- The actual original analytic NODE local model is
attached to the SAME global extended point carrier.

On t≠0 it uses the EXISTING old original neck open
embedding; on t=0 it uses the exact original marked
positive/negative branch maps proved earlier. The
physical local equation is t=z*w in all three cases. -/
noncomputable def OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended
    (zw : P.CentralNodeLocal) : P.ExtendedPoints := by
  by_cases ht : P.centralNodeParameter zw = 0
  · by_cases hw : zw.val.2 = 0
    · let z : P.CentralPlusCoordinate :=
        ⟨zw.val.1,zw.property.1⟩
      exact Sum.inr (P.centralPlusBranchToOriginal z)
    · let w : P.CentralMinusCoordinate :=
        ⟨zw.val.2,zw.property.2.1⟩
      exact Sum.inr (P.centralMinusBranchToOriginal w)
  · let zwn : P.CentralNodeNoncentral :=
      ⟨zw.val,zw.property,ht⟩
    exact Sum.inl (P.centralNoncentralIntoOld zwn)

/-- The local smoothing map ALWAYS has precisely
parameter t=zw. On the t=0 axes this means the
original actual central Quot lies over complex zero;
on t!=0 this uses the proven OLD original family
joint-neck parameter identity.

This is the exact equation of the ORIGINAL family
over its new central marked node at the set level. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended_parameter
    (zw : P.CentralNodeLocal) :
    P.extendedParameter (P.centralLocalIntoExtended zw) =
      P.centralNodeParameter zw := by
  unfold OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended
  split_ifs with ht hw
  · exact ht.symm
  · exact ht.symm
  · exact P.centralNoncentralIntoOld_parameter
      ⟨zw.val,zw.property,ht⟩

/-- On a NONCENTRAL local analytic model point, the
extended attachment reduces to exactly the
PREVIOUSLY constructed old real original sewn family
neck map, with no new smoothing or component choice. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended_nonzero
    (zw : P.CentralNodeLocal)
    (ht : P.centralNodeParameter zw ≠ 0) :
    P.centralLocalIntoExtended zw =
      Sum.inl
        (P.centralNoncentralIntoOld
          ⟨zw.val,zw.property,ht⟩) := by
  unfold OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended
  simp only [dif_neg ht]

/-- On the ACTUAL central positive coordinate axis w=0
the attachment is the true original plus projective
curve marked branch, not an abstract node chart. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended_plusAxis
    (zw : P.CentralNodeLocal)
    (hw : zw.val.2 = 0) :
    P.centralLocalIntoExtended zw =
      Sum.inr
        (P.centralPlusBranchToOriginal
          ⟨zw.val.1,zw.property.1⟩) := by
  have ht : P.centralNodeParameter zw = 0 := by
    unfold OriginalFixedTwoCurvePlumbing.centralNodeParameter
    rw [hw,mul_zero]
  unfold OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended
  simp only [dif_pos ht,dif_pos hw]

/-- The central negative coordinate axis (z=0,w≠0)
is attached to its independently ORIGINAL minus compact
curve marked branch at the EXACT unchanged coordinate w. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended_minusAxis
    (zw : P.CentralNodeLocal)
    (hz : zw.val.1 = 0)
    (hw : zw.val.2 ≠ 0) :
    P.centralLocalIntoExtended zw =
      Sum.inr
        (P.centralMinusBranchToOriginal
          ⟨zw.val.2,zw.property.2.1⟩) := by
  have ht : P.centralNodeParameter zw = 0 := by
    unfold OriginalFixedTwoCurvePlumbing.centralNodeParameter
    rw [hz,zero_mul]
  unfold OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended
  simp only [dif_pos ht,dif_neg hw]

/-- The SAME ORIGINAL two marked compact-curve center
points are represented by the unique local analytic
coordinate origin (0,0) over t=0. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocal_origin_is_old_node :
    P.centralLocalIntoExtended
        ⟨(0,0),P.centralNodeLocal_origin⟩ =
      Sum.inr P.centralNode := by
  rw [P.centralLocalIntoExtended_plusAxis _ rfl]
  exact congrArg Sum.inr P.centralPlusBranch_zero_node

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
