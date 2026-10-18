module

public import RequestProject.DRR.Divisor.OriginalTwoOrderStrictForcedDeterminantLattice
public import RequestProject.SerreLambda.IntegralDeterminantLineMaps
public import RequestProject.SerreLambda.SquareZeroDeterminantLatticeCore

/-!
# R32: actual F/E determinant basis change, without equating chosen bases

The R31 original strict and forced total-quotient determinant-line
maps are equal in the target basis transported from E/F along the
forced original geometric/theta quotient equivalence.

The independently constructed original F/E finite-flat determinant
data has a DIFFERENT chosen generic-fibre basis. Its determinant
lattice is the same canonical lattice for the same underlying
finite-projective O_K-module, but its BASIS is not definitionally
equal to the transported one.

This file uses the PREEXISTING `integralDeterminantEquiv` for the
literal identity map of the true original F/E quotient module,
with `canLattice_map_baseChangeEquiv` proving preservation of the
canonical integral lattice. It is the actual integral determinant
change-of-basis between the forced transported target and the
independently selected F/E target, not an arbitrary scalar.

Composing with the R31 strict and forced line maps gives equality
on the independently selected original F/E determinant line.
This repairs the exact R31 leaf 31g. It does NOT establish
the remaining comparison of the TWO original supported divisor
row determinants or their full graded Koszul permutation.

All new source candidates are UNCOMPILED: no typecheck/CI/axioms.

**2026-10-14 repair.** The original body applied `integralDeterminantEquiv`
to two bases indexed by `Fin` of different (non-definitionally equal)
ranks, which cannot typecheck. It now uses the checked generic
`SerreLambda.SquareZeroDeterminantLatticeCore.integralDataLatticeEquiv`
with the rank cast `IntegralDeterminantData.rank_eq_of_equiv`.
This geometric specialization itself remains uncompiled.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.SerreLambda
open ArithCoh.DRR.InsertionMaps
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- ACTUAL determinant lattice comparison between the transported
F/E basis and the INDEPENDENT original F/E determinant basis,
using the identity on the same integral H0 module. -/
def originalTwoOrderForcedToIndependentTargetDeterminant
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoOrderForcedTargetDetData C E F N hN).lattice ≃ₗ[𝓞 K]
      (originalDoubleSupportedConcentratedDetData C F E N hN).lattice := by
  let Q := TwoTermH0 (ExtensionModel.quotientDifferential
    (dC := commonCechTruncation C
      (originalDoubleSupportedQuotient C F E N)))
  let p := originalTwoOrderForcedTargetDetData C E F N hN
  let q := originalDoubleSupportedConcentratedDetData C F E N hN
  haveI : Module.Finite (𝓞 K) Q := by
    haveI := originalDoubleSupportedS6H0_finite C F E N hN
    exact Module.Finite.equiv
      (originalDoubleSupportedConcentratedH0Equiv C F E N).symm
  -- The two data have generically different rank indices
  -- (`Fin` of two independently computed cardinals), so the earlier direct
  -- `integralDeterminantEquiv p.basis q.basis` was ill-typed. The checked
  -- generic core supplies the rank cast from the identity equivalence.
  exact integralDataLatticeEquiv p q
    (IntegralDeterminantData.rank_eq_of_equiv p q (LinearEquiv.refl (𝓞 K) Q))
    (LinearEquiv.refl (𝓞 K) Q)

/-- The STRICT and FORCED original E/F→F/E quotient
order maps induce the SAME integral determinant-line
map to the independently chosen TRUE F/E determinant datum.
No equality of bases or Picard-class shortcut is assumed. -/
theorem originalTwoOrderStrictForcedIndependentDeterminant_agree
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoOrderStrictDeterminantLatticeEquiv C E F N hN).trans
      (originalTwoOrderForcedToIndependentTargetDeterminant
        C E F N hN) =
    (originalTwoOrderForcedDeterminantLatticeEquiv C E F N hN).trans
      (originalTwoOrderForcedToIndependentTargetDeterminant
        C E F N hN) := by
  rw [originalTwoOrderStrictForcedDeterminantLattice_agree
    C E F N hN]

end ArithCoh.DRR.Divisor
