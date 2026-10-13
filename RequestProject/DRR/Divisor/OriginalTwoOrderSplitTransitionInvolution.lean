module

public import RequestProject.DRR.Divisor.OriginalTwoOrderSplitQuotientTransition
public import RequestProject.DRR.Divisor.OriginalDoubleQuotientOrderInvolution

/-!
# DRR R28: forced original chosen-quotient transitions are exactly reversible

The R28 forced E/F→F/E CHOSEN total-quotient coordinate comparison
is defined from ACTUAL original integral maps:

    T_EF_to_FE = theta_EF ≫ geometric_cokernel_swap ≫ theta_FE^{-1}.

The reverse comparison is independently constructed with the two
Cartier divisors interchanged. Its equality with the inverse of
T_EF_to_FE does NOT require theta_EF=theta_FE or either correction
to have determinant 1.

The geometric middle cokernel swaps are now proved to be
genuine inverses as sheaf/S6/H0 maps by their universal
epic quotient projections. Therefore the two forced chosen
coordinate transitions are genuine inverses over O_K.

This closes an explicit COCYCLE/REVERSIBILITY leaf of the
two-order integral quotient model identification, without
assuming any nonacyclic H0(N)→H0(Q_EF) surjectivity.

It does NOT determine the quotient-factor determinant
permutation sign or compare the two PUBLISHED
arithmeticTwoStageInsertion maps. The actual finite
degree-zero filtered model comparison and extension-block
compatibility remain open.

Uncompiled original Lean source, no axiom audit executed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Reversing the two original finite quotient coordinate
changes is the ACTUAL identity over O_K, even though the
independent original R27 correction automorphisms may be
nontrivial. The proof uses the genuinely normalized
GEOMETRIC cokernel involution. -/
theorem originalTwoOrderSplitQuotientTransition_involution
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoOrderSplitQuotientTransition C E F N hN).trans
      (originalTwoOrderSplitQuotientTransition C F E N hN) =
    LinearEquiv.refl (𝓞 K)
      (TwoTermH0 (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) := by
  let e := originalTwoStageTotalQuotientDefectEquiv C E F N hN
  let f := originalTwoStageTotalQuotientDefectEquiv C F E N hN
  let s := originalDoubleQuotientOrderH0Equiv C E F N hN
  let t := originalDoubleQuotientOrderH0Equiv C F E N hN
  have hswap : s.trans t = LinearEquiv.refl (𝓞 K) _ :=
    originalDoubleQuotientOrderH0_involution C E F N hN
  apply LinearEquiv.ext
  intro x
  change e.symm (t (f (f.symm (s (e x))))) = x
  calc
    e.symm (t (f (f.symm (s (e x))))) =
      e.symm (t (s (e x))) := by
        rw [f.apply_symm_apply]
    _ = e.symm (e x) := by
      have hh := LinearEquiv.congr_fun hswap (e x)
      exact congrArg e.symm hh
    _ = x := e.symm_apply_apply x

/-- The reverse of the original R28 forced transition
is the same map as the independently constructed
opposite-order transition, with no normalization scalar. -/
theorem originalTwoOrderSplitQuotientTransition_reverse
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalTwoOrderSplitQuotientTransition C F E N hN =
      (originalTwoOrderSplitQuotientTransition C E F N hN).symm := by
  apply LinearEquiv.ext
  intro x
  let a := originalTwoOrderSplitQuotientTransition C E F N hN
  have hh := LinearEquiv.congr_fun
    (originalTwoOrderSplitQuotientTransition_involution C E F N hN)
    (a.symm x)
  change
    (originalTwoOrderSplitQuotientTransition C F E N hN)
      (a (a.symm x)) = a.symm x at hh
  rw [a.apply_symm_apply] at hh
  exact hh

end ArithCoh.DRR.Divisor
