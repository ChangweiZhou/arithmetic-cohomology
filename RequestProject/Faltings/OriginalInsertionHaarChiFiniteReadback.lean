import RequestProject.Faltings.OriginalSupportedQuotientHaarDeterminant
import RequestProject.Faltings.OriginalBaseHaarNormalization

/-! Actual χ finite readback after evaluating the SAME supported quotient
covolume. The actual pointLambda density values remain visible: no original
complex insertion or all-support product-metric identity is assumed. -/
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
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

theorem originalPointNormHaarChi_insertion_finite
    (νA : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding (twistDown E.ι N)) → ℝ)
    (νB : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding N) → ℝ)
    (hνA : ∀ w x, x ≠ 0 → 0 < νA w x)
    (hνB : ∀ w x, x ≠ 0 → 0 < νB w x) :
    (chiDensity% originalPointNormHaarChi) C N hN νB -
      (chiDensity% originalPointNormHaarChi) C (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN) νA =
      -Real.log ((finiteReadback% originalInsertionHaarFactor) C E N hN) -
        Real.log (FractionalIdeal.absNorm
          (ActualRR.fractionalCoordinates (originalSupportedQDetData C E N hN).lattice :
            FractionalIdeal (𝓞 K)⁰ K) : ℝ) -
        ((∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log
          (νB w ((chiDensity% originalPointVolumeElement) C N hN w.embedding))) -
         ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log
          (νA w ((chiDensity% originalPointVolumeElement) C (twistDown E.ι N)
            (locallyRankOne_twistDown E.ι N E.cartier hN) w.embedding))) := by
  let I := ActualRR.fractionalCoordinates (originalSupportedQDetData C E N hN).lattice
  have hI : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I))
  have hB : ZLattice.covolume (mixedEmbedding.integerLattice K) volume ≠ 0 :=
    ZLattice.covolume_ne_zero _ volume
  have hQ : (finiteReadback% originalInsertionQuotientVolume) C E N hN =
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        ZLattice.covolume (mixedEmbedding.integerLattice K) volume ^
          (originalSupportedQDetData C E N hN).rank :=
    originalSupportedQuotientHaar_det C E N hN
  rw [originalPointNormHaarChi_insertion_readback C E N hN νA νB hνA hνB,
    originalBaseHaar_log_normalization, hQ,
    Real.log_mul hI (pow_ne_zero _ hB), Real.log_pow]
  change -Real.log _ - (Real.log (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) +
      (originalHRRank C (restrictQuot E.ι N) 0 : ℝ) * Real.log _) +
      (originalHRRank C (restrictQuot E.ι N) 0 : ℝ) * Real.log _ - _ = _
  ring

#print axioms originalPointNormHaarChi_insertion_finite
end ArithCoh.Faltings.RiemannRochConstruction
