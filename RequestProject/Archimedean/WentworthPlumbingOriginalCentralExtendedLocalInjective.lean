module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedTopology
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralAxesMarkedAttachment
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNoncentralOldFamily

set_option autoImplicit false

/-!
# EXACT INJECTIVITY OF THE NEW zw=t NODE CHART INTO THE SAME ORIGINAL EXTENDED FAMILY

The previous source glued the true noncentral original
sewn projective-curve family, the old central original
marked-point quotient and the new analytic (z,w) local
node model onto ONE set of extended total points. It
also constructed a genuine joint total topology by
quotienting the sum of those THREE real topological
carriers, and proved the parameter t=zw remains continuous.

For the analytic node model to be a CHART of the
extended total family it must be INJECTIVE, including
across the central t=0 axes.

This file proves that directly, using only actual
original geometric comparisons:

1. The central zero fibre of the local model is the
   union of two axes z=0 or w=0. On w=0 it maps
   through the ORIGINAL positive marked curve; on
   w≠0,z=0 through the ORIGINAL negative marked curve.
2. Each original central branch map is injective
   because the original full compact projective
   curve is not collapsed, and its marked chart
   inverse is injective on its TRUE chart target.
3. A positive-axis point cannot map to a
   nonzero negative-axis point: the earlier original
   `centralBranches_cross_iff_zero` proves two
   original branches meet only when BOTH coordinates
   are exactly zero.
4. Thus the model central zero fibre injects into
   the actual old central compact-curve quotient.
5. Two attached model points over distinct original
   t cannot coincide because the ORIGINAL parameter
   map is literally zw. For nonzero common t,
   their equality reduces to the previous genuine
   noncentral original neck open embedding, which
   was already proved injective.

This proves literal injectivity of the full local
`centralLocalIntoExtended` point map across t=0,
with no independently supplied node chart.

To promote the map to an OPEN EMBEDDING, its
image must still be proved open in the exact
new FINAL extended topology, with a continuous
inverse; those are the next separate geometric
topology gates.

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

/-- The genuine t=0 FIBRE of the local analytic node
chart, not an abstract sum of two axes; its carrier
inherits exactly the induced complex-coordinate topology. -/
abbrev OriginalFixedTwoCurvePlumbing.CentralNodeZeroPoints :=
  {zw : P.CentralNodeLocal // P.centralNodeParameter zw = 0}

/-- On the true central local zero fibre, attach the
point to the SAME previously constructed original
central quotient of the two unchanged marked curves. -/
noncomputable def OriginalFixedTwoCurvePlumbing.centralZeroIntoOriginal
    (zw : P.CentralNodeZeroPoints) : P.CentralPoints := by
  by_cases hw : zw.val.val.2 = 0
  · exact P.centralPlusBranchToOriginal
      ⟨zw.val.val.1,zw.val.property.1⟩
  · exact P.centralMinusBranchToOriginal
      ⟨zw.val.val.2,zw.val.property.2.1⟩

/-- The full extended local attachment on t=0 is
EXACTLY the original point quotient attachment of
the local coordinate axes, with NO new central points. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocal_zero_eq
    (zw : P.CentralNodeZeroPoints) :
    P.centralLocalIntoExtended zw.val =
      Sum.inr (P.centralZeroIntoOriginal zw) := by
  unfold OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended
    OriginalFixedTwoCurvePlumbing.centralZeroIntoOriginal
  simp only [dif_pos zw.property]

/-- The central ORIGINAL z-axis and w-axis attachment
is actually INJECTIVE on the entire union of local
central coordinate axes. If the images are on
different original branches, the prior central
cross-identity forces BOTH coordinates to vanish,
which is incompatible with the chosen nonzero
negative-axis case. -/
theorem OriginalFixedTwoCurvePlumbing.centralZeroIntoOriginal_injective :
    Function.Injective P.centralZeroIntoOriginal := by
  classical
  intro x y h
  by_cases hxw : x.val.val.2 = 0
  · by_cases hyw : y.val.val.2 = 0
    · have hPlus :
          P.centralPlusBranchToOriginal
            ⟨x.val.val.1,x.val.property.1⟩ =
          P.centralPlusBranchToOriginal
            ⟨y.val.val.1,y.val.property.1⟩ := by
        simpa [OriginalFixedTwoCurvePlumbing.centralZeroIntoOriginal,
          hxw,hyW := hyw] using h
      have hz := congrArg Subtype.val
        (P.centralPlusBranch_injective hPlus)
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext hz (hxw.trans hyw.symm)
    · have hCross :
          P.centralPlusBranchToOriginal
            ⟨x.val.val.1,x.val.property.1⟩ =
          P.centralMinusBranchToOriginal
            ⟨y.val.val.2,y.val.property.2.1⟩ := by
        simpa [OriginalFixedTwoCurvePlumbing.centralZeroIntoOriginal,
          hxw,hyw] using h
      have hZero :=
        (P.centralBranches_cross_iff_zero _ _).mp hCross
      exact False.elim (hyw hZero.2)
  · have hxz : x.val.val.1 = 0 := by
      have hz0 : x.val.val.1 * x.val.val.2 = 0 := x.property
      exact (mul_eq_zero.mp hz0).resolve_right hxw
    by_cases hyw : y.val.val.2 = 0
    · have hCross :
          P.centralPlusBranchToOriginal
            ⟨y.val.val.1,y.val.property.1⟩ =
          P.centralMinusBranchToOriginal
            ⟨x.val.val.2,x.val.property.2.1⟩ := by
        have hRev := h.symm
        simpa [OriginalFixedTwoCurvePlumbing.centralZeroIntoOriginal,
          hxw,hyw] using hRev
      have hZero :=
        (P.centralBranches_cross_iff_zero _ _).mp hCross
      exact False.elim (hxw hZero.2)
    · have hyz : y.val.val.1 = 0 := by
        have hz0 : y.val.val.1 * y.val.val.2 = 0 := y.property
        exact (mul_eq_zero.mp hz0).resolve_right hyw
      have hMinus :
          P.centralMinusBranchToOriginal
            ⟨x.val.val.2,x.val.property.2.1⟩ =
          P.centralMinusBranchToOriginal
            ⟨y.val.val.2,y.val.property.2.1⟩ := by
        simpa [OriginalFixedTwoCurvePlumbing.centralZeroIntoOriginal,
          hxw,hyw] using h
      have hw := congrArg Subtype.val
        (P.centralMinusBranch_injective hMinus)
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext (hxz.trans hyz.symm) hw

/-- If two ORIGINAL total node-local points represent
the SAME extended sewn-family point then their real
parameters t=zw are equal (not merely their
noncentral equivalence classes). -/
theorem OriginalFixedTwoCurvePlumbing.centralLocal_same_parameter
    (x y : P.CentralNodeLocal)
    (h : P.centralLocalIntoExtended x =
      P.centralLocalIntoExtended y) :
    P.centralNodeParameter x = P.centralNodeParameter y := by
  have hp := congrArg P.extendedParameter h
  rw [P.centralLocalIntoExtended_parameter,
    P.centralLocalIntoExtended_parameter] at hp
  exact hp

/-- MAIN central point-set geometric compatibility:
the ACTUAL local analytic model `zw=t` injects into
the SAME original unpunctured total sewn family
including t=0. The proof uses old marked-curve
branch injectivity at zero and old real joint
neck injectivity at t!=0, not an axiom asserting
a node chart. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended_injective :
    Function.Injective P.centralLocalIntoExtended := by
  intro x y heq
  have hp := P.centralLocal_same_parameter x y heq
  by_cases hx : P.centralNodeParameter x = 0
  · have hy : P.centralNodeParameter y = 0 := hp.symm ▸ hx
    have hCentral :
        P.centralZeroIntoOriginal ⟨x,hx⟩ =
          P.centralZeroIntoOriginal ⟨y,hy⟩ := by
      have h := heq
      rw [P.centralLocal_zero_eq ⟨x,hx⟩,
        P.centralLocal_zero_eq ⟨y,hy⟩] at h
      exact Sum.inr.inj h
    exact congrArg Subtype.val
      (P.centralZeroIntoOriginal_injective hCentral)
  · have hy : P.centralNodeParameter y ≠ 0 := by
      intro h0
      exact hx (hp.trans h0)
    have hOld := heq
    rw [P.centralLocalIntoExtended_nonzero x hx,
      P.centralLocalIntoExtended_nonzero y hy] at hOld
    have hSame : P.centralNoncentralIntoOld
        ⟨x.val,x.property,hx⟩ =
      P.centralNoncentralIntoOld
        ⟨y.val,y.property,hy⟩ :=
      Sum.inl.inj hOld
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    have hInjective : Function.Injective
        P.centralNoncentralIntoOld :=
      P.centralNoncentralIntoOld_isOpenEmbedding.injective
    exact Subtype.ext (congrArg Subtype.val
      (hInjective hSame))

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
