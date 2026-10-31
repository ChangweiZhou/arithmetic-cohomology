module

public import RequestProject.DRR.Divisor.OriginalTwoOrderConnectingObstructionFactor

/-!
# R29: the precise two-order quotient transition defect lives on im(delta) ⊆ H1

The previous R29 producer constructed two ORIGINAL integral transition
maps on the full finite total quotient H0 modules:
  strict_T : induced by the real homotopy-strict E/F→F/E
    finite-projective ambient comparison and kernel square,
  geom_T : the original R28 forced theta-corrected geometric swap.

Their difference Δ vanishes on the ACTUAL image of the
nonacyclic original ambient H0, which equals ker δ by the
pinned Snake exactness theorem. It therefore factors through

  H0(Q_EF)/ker δ ≃ im(δ) ⊆ H1(double-kernel).

This module records that factorization on the exact IMAGE of
the ORIGINAL connecting morphism, rather than an unrelated
abstract quotient module, using the PINNED
`LinearMap.quotKerEquivRange` theorem.

The resulting explicit O_K-linear map

       omega_EF : im(δ_EF) -> H0(Q_FE)

is the UNIQUE remainder of the genuine strict-versus-geometric
quotient comparison. We prove a pointwise equality
  Δ(x) = omega_EF(δ_EF(x))
for EVERY original supported total-quotient H0 class x,
including ones not reached by ambient H0.

Consequently the full transition compatibility is EQUIVALENT to
the SINGLE concrete condition omega_EF = 0. This is a true
mathematical characterization and not an assumption that the
condition holds. The nonzero connecting image retains full
integral H1 torsion/free contributions.

Further work must compute omega_EF using the ORIGINAL finite
off-diagonal extension blocks and compare its determinant
normalization, then calculate the quotient-factor graded
Koszul permutation. No Lean compilation or kernel audit.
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

/-- The original R29 TWO-ORDER quotient defect lives on the
ACTUAL IMAGE of the Snake connecting map into full H1
of the original finite double-Cartier kernel complex.

This is not a freely chosen scalar or a class-level comparison:
it is constructed from the exact O_K-linear maps of the two
true original finite-model quotient transitions. -/
def originalTwoOrderConnectingImageDefect
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    LinearMap.range
      (originalFiniteStageTotalExact C E F N hN).connecting
      →ₗ[𝓞 K]
    TwoTermH0 (ExtensionModel.quotientDifferential
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C F E N))) :=
  (originalTwoOrderConnectingObstructionMap C E F N hN).comp
    (originalTwoOrderConnectingObstructionEquiv C E F N hN).symm.toLinearMap

/-- EXACT integral coordinate formula for the discrepancy of the
two original quotient-order maps, with its ORIGINAL
nonacyclic connecting-class argument. No H1 vanishing is used. -/
theorem originalTwoOrderTransitionDifference_fromConnecting
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : TwoTermH0
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N)))) :
    ((originalTwoOrderStrictSplitQuotientChainMap C E F N hN).H0map -
      (originalTwoOrderSplitQuotientConcentratedTransition
        C E F N hN).H0map) x =
    (originalTwoOrderConnectingImageDefect C E F N hN)
      ⟨(originalFiniteStageTotalExact C E F N hN).connecting x,
        ⟨x, rfl⟩⟩ := by
  let δ := (originalFiniteStageTotalExact C E F N hN).connecting
  let kerδ := LinearMap.ker δ
  let e := originalTwoOrderConnectingObstructionEquiv C E F N hN
  let Δ := (originalTwoOrderStrictSplitQuotientChainMap C E F N hN).H0map -
    (originalTwoOrderSplitQuotientConcentratedTransition C E F N hN).H0map
  let omega := originalTwoOrderConnectingObstructionMap C E F N hN
  have he : e.symm ⟨δ x, ⟨x, rfl⟩⟩ = kerδ.mkQ x := by
    exact LinearMap.quotKerEquivRange_symm_apply_image δ x ⟨x,rfl⟩
  change Δ x = omega (e.symm ⟨δ x, ⟨x, rfl⟩⟩)
  rw [he]
  exact (Submodule.liftQ_apply kerδ Δ _ x).symm

/-- The full original E/F→F/E quotient map comparison holds on
EVERY integral total-quotient H0 class IFF the explicit
connecting-image defect omega_EF vanishes.

This is the smallest precise remaining nonacyclic extension
leaf and does not pretend its zero condition is proved. -/
theorem originalTwoOrderConnectingImageDefect_zero_iff
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalTwoOrderConnectingImageDefect C E F N hN = 0 ↔
      (originalTwoOrderStrictSplitQuotientChainMap C E F N hN).H0map =
        (originalTwoOrderSplitQuotientConcentratedTransition
          C E F N hN).H0map := by
  constructor
  · intro hz
    apply LinearMap.ext
    intro x
    have h := originalTwoOrderTransitionDifference_fromConnecting
      C E F N hN x
    rw [hz, LinearMap.zero_apply] at h
    exact sub_eq_zero.mp h
  · intro h
    apply LinearMap.ext
    rintro ⟨a, ⟨x,hx⟩⟩
    subst a
    have hh := originalTwoOrderTransitionDifference_fromConnecting
      C E F N hN x
    rw [h, sub_self] at hh
    exact hh.symm

end ArithCoh.DRR.Divisor
