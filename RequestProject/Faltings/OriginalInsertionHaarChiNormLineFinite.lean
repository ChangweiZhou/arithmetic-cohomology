import RequestProject.Faltings.OriginalSupportedNormLineHaarFinite
import RequestProject.Faltings.OriginalInsertionHaarChiFiniteReadback

/-! The literal original arithmetic χ expression after the finite norm-line
numerator/unit-denominator conversion. The exact weighted archimedean terms
remain visible, without assuming the missing original fibre-norm comparison. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped TensorProduct BigOperators Classical nonZeroDivisors
local macro "chiDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "finiteReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionHaarChiReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "normLineFinite%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalSupportedNormLineHaarFinite
    `ArithCoh.Faltings.RiemannRochConstruction.normLineCanonical_absNorm)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

theorem originalPointNormHaarChi_insertion_normLine_finite
    (νA : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding (twistDown E.ι N)) → ℝ)
    (νB : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding N) → ℝ)
    (hνA : ∀ w x, x ≠ 0 → 0 < νA w x)
    (hνB : ∀ w x, x ≠ 0 → 0 < νB w x) :
    (chiDensity% originalPointNormHaarChi) C N hN νB -
      (chiDensity% originalPointNormHaarChi) C (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN) νA =
      -Real.log (FractionalIdeal.absNorm
          (ActualRR.fractionalCoordinates (originalSupportedNormLineCanonicalLattice C E N hN) :
            FractionalIdeal (𝓞 K)⁰ K) : ℝ) -
        Real.log (FractionalIdeal.absNorm
          (ActualRR.fractionalCoordinates (originalSupportedUnitQDetData C E).lattice :
            FractionalIdeal (𝓞 K)⁰ K) : ℝ) +
        Real.log (∏ w : InfinitePlace K,
          (w (originalSupportedNormLineBasisChangeScalar C E N hN)) ^ w.mult) -
        Real.log ((finiteReadback% originalInsertionHaarFactor) C E N hN) -
        ((∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log
          (νB w ((chiDensity% originalPointVolumeElement) C N hN w.embedding))) -
         ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log
          (νA w ((chiDensity% originalPointVolumeElement) C (twistDown E.ι N)
            (locallyRankOne_twistDown E.ι N E.cartier hN) w.embedding))) := by
  let IQ := ActualRR.fractionalCoordinates (originalSupportedQDetData C E N hN).lattice
  let IU := ActualRR.fractionalCoordinates (originalSupportedUnitQDetData C E).lattice
  have hQ : (FractionalIdeal.absNorm (IQ : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero IQ))
  have hU : (FractionalIdeal.absNorm (IU : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero IU))
  have hs : originalSupportedNormLineBasisChangeScalar C E N hN ≠ 0 :=
    div_ne_zero (originalSupportedBasisChangeScalar_ne_zero C E N hN)
      (originalSupportedUnitBasisChangeScalar_ne_zero C E)
  have hW : (∏ w : InfinitePlace K,
      (w (originalSupportedNormLineBasisChangeScalar C E N hN)) ^ w.mult) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro w _
    exact pow_ne_zero _ (InfinitePlace.pos_iff.mpr hs).ne'
  have hl := congrArg Real.log ((normLineFinite%) C E N hN)
  rw [Real.log_mul hW (div_ne_zero hQ hU), Real.log_div hQ hU] at hl
  rw [originalPointNormHaarChi_insertion_finite C E N hN νA νB hνA hνB]
  linarith

#print axioms originalPointNormHaarChi_insertion_normLine_finite
end ArithCoh.Faltings.RiemannRochConstruction
