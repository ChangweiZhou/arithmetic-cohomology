module

public import RequestProject.DRR.Divisor.OriginalTwoOrderSquareZeroQuotientShear

/-!
# DRR R30 — square-zero shear yields a GENUINE integral two-order quotient isomorphism

Previous rounds had a forced geometric E/F→F/E quotient integral
equivalence and an independently induced strict finite E/F→F/E
quotient map. The latter was only known to agree on the
image of ambient H0, and the difference was an explicit map
Omega on the NONACYCLIC H1 connecting image.

R30 proves the key stronger theorem, using both true Snake
connecting naturalities: the strict and geometric transitions
differ by a SQUARE-ZERO O_K-linear shear S, on the actual
total-supported finite quotient H0. The original off-diagonal
differentials and nonzero double-kernel H1 are NOT discarded.

Elementary integral algebra now gives an explicit inverse:
  (id+S) (id-S) = (id-S) (id+S) = id
because S²=0, with NO tensoring with the fraction field.
We construct this actual `LinearEquiv` on the true original
H0 module, and compose with the forced geometric order-swap
equivalence to obtain a TRUE O_K-linear equivalence whose
underlying map is exactly the previously constructed
STRICT original finite quotient transition.

This closes a genuine finite-projective quotient-invertibility
gap without claiming the difference Omega itself vanishes.
Mathematically, over the characteristic-zero fraction field,
the nilpotent shear also has determinant one. The matching
integral determinant-line statement and the exact graded
Koszul permutation between the two PUBLISHED original
arithmeticTwoStageInsertion maps are still separate
formalization obligations.

All Lean declarations are UNCOMPILED source candidates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Genuine integral unipotent equivalence of the ORIGINAL
total E/F supported quotient H0: its inverse is id-S,
since the ACTUAL two-order geometric defect shear satisfies S²=0.
No H1 vanishing, finite-free basis or extension to K. -/
def originalTwoOrderIntegralQuotientShearEquiv
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermH0 (ExtensionModel.quotientDifferential
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) ≃ₗ[𝓞 K]
    TwoTermH0 (ExtensionModel.quotientDifferential
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) := by
  let S := originalTwoOrderIntegralQuotientShear C E F N hN
  have hS : S ∘ₗ S = 0 :=
    originalTwoOrderIntegralQuotientShear_square_zero C E F N hN
  have hS2 (x) : S (S x) = 0 :=
    LinearMap.congr_fun hS x
  exact {
    toFun := fun x => x + S x
    invFun := fun x => x - S x
    left_inv := by
      intro x
      change (x + S x) - S (x + S x) = x
      rw [map_add, hS2]
      abel
    right_inv := by
      intro x
      change (x - S x) + S (x - S x) = x
      rw [map_sub, hS2]
      abel
    map_add' := by
      intro x y
      simp only [map_add]
      abel
    map_smul' := by
      intro r x
      simp only [map_smul]
      module
  }

/-- The original integral quotient shear equivalence has
EXACTLY the map id+S, with the original S calculated
from strict and geometric finite quotient transitions. -/
theorem originalTwoOrderIntegralQuotientShearEquiv_apply
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : TwoTermH0 (ExtensionModel.quotientDifferential
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N)))) :
    originalTwoOrderIntegralQuotientShearEquiv C E F N hN x =
      x + originalTwoOrderIntegralQuotientShear C E F N hN x := rfl

/-- A TRUE O_K-linear equivalence implementing the STRICT
finite E/F→F/E quotient comparison, combining the
SQUARE-ZERO correction and the actual forced geometric
cokernel swap. The original R29 obstruction Omega need
NOT be zero for this equivalence to exist. -/
def originalTwoOrderStrictFiniteQuotientEquiv
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermH0 (ExtensionModel.quotientDifferential
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) ≃ₗ[𝓞 K]
    TwoTermH0 (ExtensionModel.quotientDifferential
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C F E N))) :=
  (originalTwoOrderIntegralQuotientShearEquiv C E F N hN).trans
    (originalTwoOrderForcedConcentratedH0Equiv C E F N hN)

/-- The original strict finite quotient chain map's H0
is LITERALLY the map underlying this integral equivalence.
This is more than a generic-fibre rank equality or an
identity only on H0 ambient images. -/
theorem originalTwoOrderStrictFiniteQuotientEquiv_toLinearMap
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoOrderStrictFiniteQuotientEquiv
      C E F N hN).toLinearMap =
    (originalTwoOrderStrictSplitQuotientChainMap C E F N hN).H0map := by
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun
    (originalTwoOrderStrictQuotient_eq_forced_comp_shear
      C E F N hN) x
  change
    (originalTwoOrderForcedConcentratedH0Equiv C E F N hN)
      (x + originalTwoOrderIntegralQuotientShear C E F N hN x) =
    (originalTwoOrderStrictSplitQuotientChainMap C E F N hN).H0map x
  exact h.symm

/-- In particular, the original strict E/F→F/E quotient map
is BIJECTIVE over O_K on the complete integral total
supported finite H0 module, including nonambient quotient
classes with NONZERO Snake connecting obstruction. -/
theorem originalTwoOrderStrictSplitQuotient_H0_bijective
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Function.Bijective
      (originalTwoOrderStrictSplitQuotientChainMap C E F N hN).H0map := by
  rw [← originalTwoOrderStrictFiniteQuotientEquiv_toLinearMap
    C E F N hN]
  exact (originalTwoOrderStrictFiniteQuotientEquiv C E F N hN).bijective

end ArithCoh.DRR.Divisor
