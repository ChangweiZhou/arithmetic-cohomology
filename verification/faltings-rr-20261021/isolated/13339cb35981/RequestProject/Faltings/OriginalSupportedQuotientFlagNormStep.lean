import RequestProject.Faltings.OriginalSupportedQuotientFlagDeterminant

/-! Finite norm recurrence for the actual determinant image of the supported-Q
flag. Its principal factor is exactly the scalar of the retained row splitting. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped TensorProduct Classical BigOperators nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

def originalQuotientFlagFractionalDet (n : ℕ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  ActualRR.fractionalCoordinates (originalQuotientFlagDetData C E N hN n).lattice

theorem originalQuotientFlagFractionalDet_step
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    (originalQuotientFlagFractionalDet C E N hN (i.val + 1) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (originalQuotientFlagDetScalar C E N hN i) *
        ((originalQuotientFlagFractionalDet C E N hN i.val : FractionalIdeal (𝓞 K)⁰ K) *
          (originalQuotientFlagFractionalIdeal C E N hN i : FractionalIdeal (𝓞 K)⁰ K)) := by
  apply FractionalIdeal.coeToSubmodule_injective
  simp only [originalQuotientFlagFractionalDet, FractionalIdeal.coe_mul,
    FractionalIdeal.coe_spanSingleton, ActualRR.fractionalCoordinates_submodule,
    originalQuotientFlagFractionalIdeal_submodule]
  exact originalQuotientFlagDetData_step C E N hN i

/-- Same weighted absolute scalar as the actual mixed-row Jacobian. -/
theorem originalQuotientFlagNorm_step
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    (FractionalIdeal.absNorm
      (originalQuotientFlagFractionalDet C E N hN (i.val + 1) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      (∏ w : InfinitePlace K, (w (originalQuotientFlagDetScalar C E N hN i)) ^ w.mult) *
        (FractionalIdeal.absNorm
          (originalQuotientFlagFractionalDet C E N hN i.val : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        (FractionalIdeal.absNorm
          (originalQuotientFlagFractionalIdeal C E N hN i : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
  have hp : (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰
      (originalQuotientFlagDetScalar C E N hN i)) : ℝ) =
      ∏ w : InfinitePlace K, (w (originalQuotientFlagDetScalar C E N hN i)) ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton,
      ← mixedEmbedding.norm_eq_norm, mixedEmbedding.norm_apply]
    simp only [mixedEmbedding.normAtPlace_apply]
  rw [originalQuotientFlagFractionalDet_step, map_mul, map_mul, Rat.cast_mul, Rat.cast_mul, hp]
  ring

#print axioms originalQuotientFlagFractionalDet_step
#print axioms originalQuotientFlagNorm_step
end ArithCoh.Faltings.RiemannRochConstruction
