import RequestProject.Faltings.OriginalSupportedQuotientHaarDeterminant
import RequestProject.Faltings.OriginalSupportedNormLineCoordinates

/-! Actual finite norm-line evaluation retaining the H0(E,O_E) denominator.
Both supported quotient volumes are normalized by their explicit plain base
powers. The only coordinate factor is the checked bQ-to-canBasis ratio scalar.
No fibre product norm or Arakelov logScale is supplied or asserted. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open scoped Classical BigOperators nonZeroDivisors
local macro "normLineHaarMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleHaarVolume
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "normLineHaarUnit%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalSupportedUnitDeterminantCoordinates
    `ArithCoh.Faltings.RiemannRochConstruction.originalSupportedUnitLine)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private theorem normLineCanonical_fractional :
    (ActualRR.fractionalCoordinates (originalSupportedNormLineCanonicalLattice C E N hN) :
      FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (originalSupportedNormLineBasisChangeScalar C E N hN) *
        (ActualRR.fractionalCoordinates (originalSupportedNormLineQuotientLattice C E N hN) :
          FractionalIdeal (𝓞 K)⁰ K) := by
  apply FractionalIdeal.coeToSubmodule_injective
  simp only [FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton,
    ActualRR.fractionalCoordinates_submodule]
  exact originalSupportedNormLineCanonicalLattice_eq C E N hN

private theorem normLineCanonical_absNorm :
    (FractionalIdeal.absNorm
      (ActualRR.fractionalCoordinates (originalSupportedNormLineCanonicalLattice C E N hN) :
        FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      (∏ w : InfinitePlace K, (w (originalSupportedNormLineBasisChangeScalar C E N hN)) ^ w.mult) *
        ((FractionalIdeal.absNorm
          (ActualRR.fractionalCoordinates (originalSupportedQDetData C E N hN).lattice :
            FractionalIdeal (𝓞 K)⁰ K) : ℝ) /
          (FractionalIdeal.absNorm
            (ActualRR.fractionalCoordinates (originalSupportedUnitQDetData C E).lattice :
              FractionalIdeal (𝓞 K)⁰ K) : ℝ)) := by
  have hp : (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰
      (originalSupportedNormLineBasisChangeScalar C E N hN)) : ℝ) =
      ∏ w : InfinitePlace K, (w (originalSupportedNormLineBasisChangeScalar C E N hN)) ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton, ← mixedEmbedding.norm_eq_norm,
      mixedEmbedding.norm_apply]
    simp only [mixedEmbedding.normAtPlace_apply]
  rw [normLineCanonical_fractional, map_mul, Rat.cast_mul, hp]
  congr 1
  simp only [originalSupportedNormLineQuotientLattice, ActualRR.fractionalCoordinates,
    map_mul, map_inv, Units.val_mul, map_units_inv, Rat.cast_mul, Rat.cast_inv, div_eq_mul_inv]

/-- Literal numerator/denominator Haar ratio in the original supported H0
carriers, evaluated against the actual canonical norm-line coordinate lattice. -/
theorem originalSupportedNormLineHaarFinite :
    (ZLattice.covolume ((normLineHaarMiddle% originalMiddleVolumeLattice) C E N hN) volume /
      ZLattice.covolume (mixedEmbedding.integerLattice K) volume ^
        (originalSupportedQDetData C E N hN).rank) /
    (ZLattice.covolume ((normLineHaarMiddle% originalMiddleVolumeLattice) C E
        (SheafOfModules.unit C.X.ringCatSheaf) ((normLineHaarUnit%) C)) volume /
      ZLattice.covolume (mixedEmbedding.integerLattice K) volume ^
        (originalSupportedUnitQDetData C E).rank) =
    (FractionalIdeal.absNorm
      (ActualRR.fractionalCoordinates (originalSupportedNormLineCanonicalLattice C E N hN) :
        FractionalIdeal (𝓞 K)⁰ K) : ℝ) /
      (∏ w : InfinitePlace K, (w (originalSupportedNormLineBasisChangeScalar C E N hN)) ^ w.mult) := by
  have hB : ZLattice.covolume (mixedEmbedding.integerLattice K) volume ≠ 0 :=
    ZLattice.covolume_ne_zero _ volume
  have hs : originalSupportedNormLineBasisChangeScalar C E N hN ≠ 0 :=
    div_ne_zero (originalSupportedBasisChangeScalar_ne_zero C E N hN)
      (originalSupportedUnitBasisChangeScalar_ne_zero C E)
  have hW : (∏ w : InfinitePlace K,
      (w (originalSupportedNormLineBasisChangeScalar C E N hN)) ^ w.mult) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro w _
    exact pow_ne_zero _ (InfinitePlace.pos_iff.mpr hs).ne'
  rw [originalSupportedQuotientHaar_det C E N hN,
    originalSupportedQuotientHaar_det C E (SheafOfModules.unit C.X.ringCatSheaf)
      ((normLineHaarUnit%) C)]
  change ((_ * _ ^ (originalSupportedQDetData C E N hN).rank) /
      _ ^ (originalSupportedQDetData C E N hN).rank) /
    ((_ * _ ^ (originalSupportedUnitQDetData C E).rank) /
      _ ^ (originalSupportedUnitQDetData C E).rank) = _
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hB),
    mul_div_cancel_right₀ _ (pow_ne_zero _ hB), normLineCanonical_absNorm C E N hN]
  exact (mul_div_cancel_left₀ _ hW).symm

#print axioms originalSupportedNormLineHaarFinite
end ArithCoh.Faltings.RiemannRochConstruction
