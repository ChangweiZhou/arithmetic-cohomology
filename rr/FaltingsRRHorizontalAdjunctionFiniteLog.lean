import FaltingsRRActualAdjunctionUnitCoordinates
import RequestProject.Faltings.Calculus.ArakelovFractionalLineDegree
import Mathlib.Tactic.Linarith

/-! SOURCE ONLY / UNCOMPILED. Product formula applied to the EXACT original
canonical scalar and its two determinant lattices. This has no metric,
residue norm, adjunction-degree, or chi hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh
open scoped Classical BigOperators nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))
local notation "DB" => (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice
local notation "DW" => originalAdjunctionDualQuotientDet C E
local notation "c" => originalAdjunctionCanonicalScalar C E hO

/-- Same lattice equation, through the existing fractional coordinate map. -/
theorem originalAdjunctionCanonicalScalar_fractional :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ c *
      ((ActualRR.fractionalCoordinates DB : FractionalIdeal (𝓞 K)⁰ K) *
        (ActualRR.fractionalCoordinates DW : FractionalIdeal (𝓞 K)⁰ K)) = 1 := by
  apply FractionalIdeal.coeToSubmodule_injective
  simp only [FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton,
    FractionalIdeal.coe_one, ActualRR.fractionalCoordinates_submodule]
  exact originalAdjunctionCanonicalScalar_lattice C E hO

/-- The exact real norm product, before logarithms. -/
theorem originalAdjunctionCanonicalScalar_normProduct :
    (∏ w : InfinitePlace K, ‖w.embedding c‖ ^ w.mult) *
      ((FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DB :
          FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DW :
          FractionalIdeal (𝓞 K)⁰ K) : ℝ)) = 1 := by
  have h := congrArg (fun I : FractionalIdeal (𝓞 K)⁰ K => (FractionalIdeal.absNorm I : ℝ))
    (originalAdjunctionCanonicalScalar_fractional C E hO)
  have hc : (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰ c) : ℝ) =
      ∏ w : InfinitePlace K, ‖w.embedding c‖ ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton, ← mixedEmbedding.norm_eq_norm,
      mixedEmbedding.norm_apply]
    simp only [mixedEmbedding.normAtPlace_apply, InfinitePlace.norm_embedding_eq]
  simpa only [map_mul, map_one, Rat.cast_mul, Rat.cast_one, hc] using h

/-- Finite input for 2b_E + deg Norm_E(SI): the SAME two canonical lattices
and the SAME scalar from the integral determinant pairing. -/
theorem originalAdjunctionCanonicalScalar_logNormProduct :
    Real.log (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DB :
        FractionalIdeal (𝓞 K)⁰ K) : ℝ) +
      Real.log (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DW :
        FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
    -(∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log ‖w.embedding c‖) := by
  have hB : (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DB :
      FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr
      (Units.ne_zero (ActualRR.fractionalCoordinates DB)))
  have hW : (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DW :
      FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr
      (Units.ne_zero (ActualRR.fractionalCoordinates DW)))
  have hc (w : InfinitePlace K) : ‖w.embedding c‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr
      (originalAdjunctionCanonicalScalar_ne_zero C E hO))
  have h := congrArg Real.log (originalAdjunctionCanonicalScalar_normProduct C E hO)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun w _ => pow_ne_zero _ (hc w)))
    (mul_ne_zero hB hW), Real.log_mul hB hW,
    Real.log_prod (fun w _ => pow_ne_zero _ (hc w)), Real.log_one] at h
  simp only [Real.log_pow] at h
  linarith only [h]
end ArithCoh.Faltings.RiemannRochConstruction
