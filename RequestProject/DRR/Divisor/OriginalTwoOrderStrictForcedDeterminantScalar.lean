module

public import RequestProject.DRR.Divisor.OriginalTwoOrderSquareZeroDeterminantLattice
public import RequestProject.DRR.Divisor.OriginalTwoOrderIntegralQuotientShearEquiv
public import RequestProject.SerreLambda.IntegralDeterminantCompositionCore

/-!
# DRR R31 — strict and forced original quotient transitions have equal determinant

Let the true original integral quotient H0 be P=H0_S6(Q_EF), and let
Q=H0_S6(Q_FE). R30 source constructed
  shear : P ≃ₗ[O_K] P,    strict : P ≃ₗ[O_K] Q,
  forced : P ≃ₗ[O_K] Q,
with strict = shear ≫ forced and shear = id + S, S² = 0.

R31 `OriginalTwoOrderSquareZeroDeterminantLattice` source shows the
genuine generic-fibre determinantScalar of shear is EXACTLY 1 in
the SAME original finite-projective Steinitz determinant data basis
p.basis, and its full integral determinant-lattice automorphism
is the identity.

Here we normalize the TARGET data by pulling p back along
`forced.symm`, using the PREEXISTING
`IntegralDeterminantData.pullback`:
  q := p.pullback forced.symm.
Then q has the genuine transported basis and THE SAME
integral determinant lattice p.lattice, by the already proved
`pullback_lattice`. In those mathematically correct coordinates
`determinantScalar_trans` gives

  detScalar(p.basis,q.basis,strict_K)
    = detScalar(p.basis,q.basis,forced_K)
        * detScalar(p.basis,p.basis,shear_K)
    = detScalar(p.basis,q.basis,forced_K).

This is a concrete equality of two original integral quotient
transport scalars, without assuming the E/F and F/E
independently chosen determinant bases are literally equal.

Remaining D2: identify this forced-target normalization with
the independent original Q_FE determinant datum via the
true geometric cokernel order map and the two supported
finite-flat determinant row maps. Then compute the exact
graded/Koszul quotient-factor permutation and connect to the
published nonacyclic arithmeticTwoStageInsertion endpoints.

No Lean compilation, kernel check or axiom audit was run.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Transport of the ORIGINAL E/F total-quotient integral
determinant data to the opposite F/E quotient using the
ACTUAL forced geometric/theta coordinate equivalence.
The target BASIS is transported; no arbitrary scalar. -/
def originalTwoOrderForcedTargetDetData
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IntegralDeterminantData (𝓞 K) K
      (TwoTermH0 (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C F E N)))) :=
  (originalDoubleSupportedConcentratedDetData C E F N hN).pullback
    (originalTwoOrderForcedConcentratedH0Equiv C E F N hN).symm

/-- The normalized target determinant lattice is LITERALLY
the existing original E/F supported total-quotient
determinant lattice. No field-only or Picard-class equality. -/
@[simp] theorem originalTwoOrderForcedTargetDetData_lattice
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoOrderForcedTargetDetData C E F N hN).lattice =
      (originalDoubleSupportedConcentratedDetData C E F N hN).lattice := rfl

/-- The actual original finite STRICT quotient transition has
the SAME generic-fibre determinant scalar as the actual FORCED
geometric/theta transition after their common genuine target
determinant basis is normalized by `pullback`.

The equality is derived from the source identity strict =
(id+S)≫forced, the original Steinitz `baseChangeEquiv`
composition, the preexisting `determinantScalar_trans`,
and the new R31 square-zero determinant-one theorem. -/
theorem originalTwoOrderStrictVsForcedDeterminantScalar
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let p := originalDoubleSupportedConcentratedDetData C E F N hN
    let q := originalTwoOrderForcedTargetDetData C E F N hN
    determinantScalar p.basis q.basis
      (baseChangeEquiv (K := K)
        (originalTwoOrderStrictFiniteQuotientEquiv C E F N hN)) =
    determinantScalar p.basis q.basis
      (baseChangeEquiv (K := K)
        (originalTwoOrderForcedConcentratedH0Equiv C E F N hN)) := by
  let p := originalDoubleSupportedConcentratedDetData C E F N hN
  let q := originalTwoOrderForcedTargetDetData C E F N hN
  let a := originalTwoOrderIntegralQuotientShearEquiv C E F N hN
  let b := originalTwoOrderForcedConcentratedH0Equiv C E F N hN
  have hbc : baseChangeEquiv (K := K) (a.trans b) =
      (baseChangeEquiv (K := K) a).trans
        (baseChangeEquiv (K := K) b) :=
    TensorProduct.AlgebraTensorModule.congr_trans
      (LinearEquiv.refl K K) (LinearEquiv.refl K K) a b
  change determinantScalar p.basis q.basis
      (baseChangeEquiv (K := K) (a.trans b)) =
    determinantScalar p.basis q.basis
      (baseChangeEquiv (K := K) b)
  rw [hbc, determinantScalar_trans p.basis p.basis q.basis
    (baseChangeEquiv (K := K) a) (baseChangeEquiv (K := K) b),
    originalTwoOrderSquareZeroDeterminantScalar_one C E F N hN,
    mul_one]

/-- Since the target basis is transported BY the original
forced quotient equivalence, BOTH original quotient
transition scalars are actually ONE in these normalized
coordinates. This is not an assumed equality between
the independently chosen E/F and F/E arithmetic data. -/
theorem originalTwoOrderStrictNormalizedDeterminantScalar_one
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let p := originalDoubleSupportedConcentratedDetData C E F N hN
    let q := originalTwoOrderForcedTargetDetData C E F N hN
    determinantScalar p.basis q.basis
      (baseChangeEquiv (K := K)
        (originalTwoOrderStrictFiniteQuotientEquiv C E F N hN)) = 1 := by
  rw [originalTwoOrderStrictVsForcedDeterminantScalar C E F N hN]
  let p := originalDoubleSupportedConcentratedDetData C E F N hN
  let b := originalTwoOrderForcedConcentratedH0Equiv C E F N hN
  change determinantScalar p.basis
    (p.basis.map (baseChangeEquiv (K := K) b))
      (baseChangeEquiv (K := K) b) = 1
  exact determinantScalar_map_basis p.basis
    (baseChangeEquiv (K := K) b)

end ArithCoh.DRR.Divisor
