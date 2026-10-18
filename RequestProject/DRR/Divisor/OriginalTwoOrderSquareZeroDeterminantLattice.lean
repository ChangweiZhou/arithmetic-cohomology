module

public import RequestProject.SerreLambda.SquareZeroIntegralDeterminantScalar
public import RequestProject.DRR.Divisor.OriginalTwoOrderIntegralQuotientShearEquiv
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedS6Determinant
public import RequestProject.DRR.InsertionMaps.DeterminantDataPullback

/-!
# DRR R31 — original square-zero shear acts trivially on its INTEGRAL determinant line

R30 constructs an actual O_K-linear square-zero endomorphism
  S_EF : H0_S6(Q_EF) → H0_S6(Q_EF)
of the original globally finite-projective double-Cartier supported
quotient. The true integral equivalence (id+S_EF) has inverse
(id-S_EF), but its determinant on the original lattice remained open.

The corresponding ExtensionModel concentrated quotient H0 is the
kernel of the ZERO differential
  H0_S6(Q_EF) -> PUnit.
Its canonical linear equivalence with the original true
H0_S6(Q_EF) makes it possible to PULL BACK the SAME original
`originalDoubleSupportedS6H0DetData`. No alternate lattice
or free module is chosen.

This source specializes the general R31 scalar-one theorem to
the ACTUAL original S and original determinant data:
  determinantScalar p.basis p.basis
    (baseChangeEquiv (id+S_EF)) = 1.

The existing integral determinant lattice equivalence
`integralDeterminantEquiv` is then attached to this ACTUAL generic
fibre automorphism, using `canLattice_map_baseChangeEquiv`.
Since its scalar is exactly one, this genuine O_K-linear
determinant-line map is the IDENTITY on the original determinant
lattice itself, not merely its class in Pic(O_K).

Thus the difference between the strict finite quotient transition
and the forced theta/geometric transition has NO determinant
scalar, even when the true connecting-image obstruction Ω is
nonzero. The original supported E/F-versus-F/E factor exchange,
the full GRADED Koszul permutation, and the published original
nonacyclic arithmeticTwoStageInsertion equality are still open.

No Lean compilation/axiom audit performed: all declarations
are committed source candidates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The actual original concentrated finite quotient H0 has its
CANONICAL O_K-linear equivalence to the unchanged S6 geometric
H0 quotient. No choice of a section or basis appears here. -/
def originalDoubleSupportedConcentratedH0Equiv
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    TwoTermH0 (ExtensionModel.quotientDifferential
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) ≃ₗ[𝓞 K]
      TwoTermH0 (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N)) where
  toFun := fun x => x.1
  invFun := fun x => ⟨x, Subsingleton.elim _ _⟩
  left_inv := by intro x; exact Subtype.ext rfl
  right_inv := by intro x; rfl
  map_add' := by intro x y; rfl
  map_smul' := by intro r x; rfl

/-- Same actual integral H0 determinant lattice as the original
supported quotient in R22, expressed on the concentrated
finite quotient carrier used by the R30 shear. -/
def originalDoubleSupportedConcentratedDetData
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IntegralDeterminantData (𝓞 K) K
      (TwoTermH0 (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N)))) :=
  (originalDoubleSupportedS6H0DetData C E F N hN).pullback
    (originalDoubleSupportedConcentratedH0Equiv C E F N)

/-- The integral determinant lattice is LITERALLY the original
R22 S6 total-quotient lattice, not a separately chosen
basis-dependent lattice or an isomorphism of Picard classes. -/
@[simp] theorem originalDoubleSupportedConcentratedDetData_lattice
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleSupportedConcentratedDetData C E F N hN).lattice =
      (originalDoubleSupportedS6H0DetData C E F N hN).lattice := rfl

/-- The ORIGINAL square-zero integral shear has exactly the
linear map id+S, so its genuine Steinitz generic-fibre
determinant scalar is one in the ACTUAL original
concentrated-quotient determinant data coordinates. -/
theorem originalTwoOrderSquareZeroDeterminantScalar_one
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let p := originalDoubleSupportedConcentratedDetData C E F N hN
    determinantScalar p.basis p.basis
      (baseChangeEquiv (K := K)
        (originalTwoOrderIntegralQuotientShearEquiv C E F N hN)) = 1 := by
  let M := TwoTermH0 (ExtensionModel.quotientDifferential
    (dC := commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N)))
  let p := originalDoubleSupportedConcentratedDetData C E F N hN
  let S := originalTwoOrderIntegralQuotientShear C E F N hN
  let e := originalTwoOrderIntegralQuotientShearEquiv C E F N hN
  haveI : Module.Finite (𝓞 K) M := by
    haveI := originalDoubleSupportedS6H0_finite C E F N hN
    exact Module.Finite.equiv
      (originalDoubleSupportedConcentratedH0Equiv C E F N).symm
  have hs : S.comp S = 0 :=
    originalTwoOrderIntegralQuotientShear_square_zero C E F N hN
  have he : e.toLinearMap = LinearMap.id + S := by
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.add_apply, LinearMap.id_apply] using
      (originalTwoOrderIntegralQuotientShearEquiv_apply C E F N hN x)
  exact determinantScalar_one_add_squareZero p S hs e he

/-- The ACTUAL integral determinant-lattice map induced by the
original O_K-linear square-zero quotient shear:
the generic fibre uses EXACTLY p.basis and
`canLattice_map_baseChangeEquiv` supplies its true
integral-lattice compatibility. No arbitrary scalar. -/
def originalTwoOrderSquareZeroDeterminantLatticeMap
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let p := originalDoubleSupportedConcentratedDetData C E F N hN
    p.lattice ≃ₗ[𝓞 K] p.lattice := by
  let M := TwoTermH0 (ExtensionModel.quotientDifferential
    (dC := commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N)))
  let p := originalDoubleSupportedConcentratedDetData C E F N hN
  let e := originalTwoOrderIntegralQuotientShearEquiv C E F N hN
  haveI : Module.Finite (𝓞 K) M := by
    haveI := originalDoubleSupportedS6H0_finite C E F N hN
    exact Module.Finite.equiv
      (originalDoubleSupportedConcentratedH0Equiv C E F N).symm
  rw [p.lattice_eq]
  exact integralDeterminantEquiv p.basis p.basis
    (baseChangeEquiv (K := K) e)
    (canLattice (𝓞 K) K M) (canLattice (𝓞 K) K M)
    (canLattice_map_baseChangeEquiv (K := K) e)

/-- The genuine original integral determinant-LINE morphism
of the full R30 square-zero shear is the IDENTITY
on the SAME total-supported O_K determinant lattice.

The assertion is stronger than generic-fibre scalar one
or equality of Picard classes. It holds for the original
finite-projective module even when it is not globally free. -/
theorem originalTwoOrderSquareZeroDeterminantLatticeMap_refl
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalTwoOrderSquareZeroDeterminantLatticeMap C E F N hN =
      LinearEquiv.refl (𝓞 K)
        (originalDoubleSupportedConcentratedDetData C E F N hN).lattice := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  have hs := originalTwoOrderSquareZeroDeterminantScalar_one C E F N hN
  change
    determinantScalar
        (originalDoubleSupportedConcentratedDetData C E F N hN).basis
        (originalDoubleSupportedConcentratedDetData C E F N hN).basis
        (baseChangeEquiv (K := K)
          (originalTwoOrderIntegralQuotientShearEquiv C E F N hN)) *
      (x : K) = (x : K)
  rw [hs, one_mul]

end ArithCoh.DRR.Divisor
