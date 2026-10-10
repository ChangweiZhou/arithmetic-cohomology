module

public import RequestProject.Archimedean.ComplexFibreIntegratedHeatSpectralGrowth
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatDiagonalTrace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! An additive interface for the actual analytic frontier. The heat trace
uses its full multiplicity index, and all zero modes are split off explicitly.
The two-term expansion has a named constant coefficient and any positive
remainder exponent. No expansion or zeta continuation for the actual curve
is asserted here. The final metric equivalence retains the derivative of the
specified continued zeta in the norm itself and exposes the necessary map
norm identity. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean
namespace HeatZetaBridge

variable {ι : Type*}

def spectralTrace (eigenvalue : ι → ℝ) (t : ℝ) : ℝ :=
  ∑' i, Real.exp (-t * eigenvalue i)

/-- Quantitative facts proved independently of a heat expansion. -/
structure SpectralControl (eigenvalue : ι → ℝ) where
  eigenvalue_nonneg : ∀ i, 0 ≤ eigenvalue i
  heat_summable : ∀ t : ℝ, 0 < t → Summable (fun i => Real.exp (-t * eigenvalue i))
  time : ℝ
  time_pos : 0 < time
  growth : ℝ
  growth_nonneg : 0 ≤ growth
  trace_le : ∀ t : ℝ, 0 < t → t ≤ time → spectralTrace eigenvalue t ≤ growth / t

def ZeroIndex (eigenvalue : ι → ℝ) := {i : ι // eigenvalue i = 0}
def PositiveIndex (eigenvalue : ι → ℝ) := {i : ι // eigenvalue i ≠ 0}

theorem SpectralControl.positive_eigenvalue {eigenvalue : ι → ℝ}
    (S : SpectralControl eigenvalue) (i : PositiveIndex eigenvalue) :
    0 < eigenvalue i.val :=
  lt_of_le_of_ne (S.eigenvalue_nonneg i.val) (Ne.symm i.property)

theorem SpectralControl.zeroIndex_finite {eigenvalue : ι → ℝ}
    (S : SpectralControl eigenvalue) : Finite (ZeroIndex eigenvalue) := by
  have hs := (S.heat_summable 1 (by norm_num)).subtype {i | eigenvalue i = 0}
  have hconst : Summable (fun _ : ZeroIndex eigenvalue => (1 : ℝ)) := by
    convert hs using 1
    funext i
    simp only [Function.comp_apply,i.property,mul_zero,Real.exp_zero]
  exact Finite.of_summable_const (by norm_num : (0 : ℝ) < 1) hconst

theorem SpectralControl.positive_heat_summable {eigenvalue : ι → ℝ}
    (S : SpectralControl eigenvalue) {t : ℝ} (ht : 0 < t) :
    Summable (fun i : PositiveIndex eigenvalue => Real.exp (-t * eigenvalue i.val)) :=
  (S.heat_summable t ht).subtype {i | eigenvalue i ≠ 0}

theorem SpectralControl.trace_nonneg {eigenvalue : ι → ℝ}
    (S : SpectralControl eigenvalue) (t : ℝ) : 0 ≤ spectralTrace eigenvalue t :=
  tsum_nonneg (fun _ => (Real.exp_pos _).le)

theorem SpectralControl.trace_eq_zeroModes_add_positive {eigenvalue : ι → ℝ}
    (S : SpectralControl eigenvalue) {t : ℝ} (ht : 0 < t) :
    spectralTrace eigenvalue t = (Nat.card (ZeroIndex eigenvalue) : ℝ) +
      ∑' i : PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val) := by
  classical
  letI : Finite (ZeroIndex eigenvalue) := S.zeroIndex_finite
  letI : Fintype (ZeroIndex eigenvalue) := Fintype.ofFinite _
  have hzero (i : ZeroIndex eigenvalue) : Real.exp (-t * eigenvalue i.val) = 1 := by
    rw [i.property,mul_zero,Real.exp_zero]
  have hsumzero : (∑' i : ZeroIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) =
      (Nat.card (ZeroIndex eigenvalue) : ℝ) := by
    simp only [hzero,tsum_fintype,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]
  have hsplit := (S.heat_summable t ht).tsum_subtype_add_tsum_subtype_compl
    {i | eigenvalue i = 0}
  change (∑' i : ZeroIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) +
    (∑' i : PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) =
      spectralTrace eigenvalue t at hsplit
  rw [hsumzero] at hsplit
  exact hsplit.symm

/-- The precise remaining two-term expansion obligation. The coefficient
`constantTerm` is the coefficient of t^0, not the coefficient of t^1. -/
structure TwoTermExpansion (eigenvalue : ι → ℝ) where
  leading : ℝ
  constantTerm : ℝ
  exponent : ℝ
  exponent_pos : 0 < exponent
  time : ℝ
  time_pos : 0 < time
  errorConstant : ℝ
  errorConstant_nonneg : 0 ≤ errorConstant
  remainder : ∀ t : ℝ, 0 < t → t ≤ time →
    |spectralTrace eigenvalue t - leading / t - constantTerm| ≤
      errorConstant * t ^ exponent

/-- Continuation is an explicit further analytic obligation. It refers to
the whole positive spectrum and the actual constant term of the expansion.
Different degrees may have different index types, eigenvalues and data. -/
structure ZetaContinuation {eigenvalue : ι → ℝ} (S : SpectralControl eigenvalue)
    (E : TwoTermExpansion eigenvalue) where
  zeta : ℂ → ℂ
  dirichlet_summable : ∀ s : ℂ, 1 < s.re →
    Summable (fun i : PositiveIndex eigenvalue => (eigenvalue i.val : ℂ) ^ (-s))
  zeta_eq_tsum : ∀ s : ℂ, 1 < s.re →
    zeta s = ∑' i : PositiveIndex eigenvalue, (eigenvalue i.val : ℂ) ^ (-s)
  differentiable_zero : DifferentiableAt ℂ zeta 0
  zero_value : zeta 0 = ((E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) : ℂ)
  pole_one : Tendsto (fun s : ℂ => (s-1) * zeta s) (𝓝[≠] 1) (𝓝 (E.leading : ℂ))

/-- The logarithm of the *positive* determinant factor:
`-(Re ζ'(0))/2 = (log det' Δ)/2`.
This is not, by itself, the correction to the Quillen norm of
`λ = det H⁰ ⊗ (det H¹)⁻¹`; that correction has the opposite sign.
No geometric determinant line is constructed by this scalar interface. -/
def zetaLogNormCorrection {eigenvalue : ι → ℝ} {S : SpectralControl eigenvalue}
    {E : TwoTermExpansion eigenvalue} (Z : ZetaContinuation S E) : ℝ := -(deriv Z.zeta 0).re / 2

/-- Quillen orientation of the *cohomological determinant* line λ:
`‖·‖_λ = ‖·‖_{L²} (det' Δ)⁻¹ᐟ²`.
The negative sign is essential; multiplying by the positive factor
instead describes the opposite spectral convention. A geometric
Quillen identification and scaling law remain independent obligations. -/
def zetaScaledNorm {eigenvalue : ι → ℝ} {S : SpectralControl eigenvalue}
    {E : TwoTermExpansion eigenvalue} (Z : ZetaContinuation S E) (sourceNorm : ℝ) : ℝ :=
  sourceNorm * Real.exp (-(zetaLogNormCorrection Z))

/-- The opposite (dual-orientation) scalar correction is retained under
an unambiguous separate name for comparisons with older ledgers. -/
def zetaDualScaledNorm {eigenvalue : ι → ℝ} {S : SpectralControl eigenvalue}
    {E : TwoTermExpansion eigenvalue} (Z : ZetaContinuation S E) (sourceNorm : ℝ) : ℝ :=
  sourceNorm * Real.exp (zetaLogNormCorrection Z)

theorem zetaScaledNorm_pos {eigenvalue : ι → ℝ} {S : SpectralControl eigenvalue}
    {E : TwoTermExpansion eigenvalue} (Z : ZetaContinuation S E) {sourceNorm : ℝ} (hs : 0 < sourceNorm) :
    0 < zetaScaledNorm Z sourceNorm :=
  mul_pos hs (Real.exp_pos _)

/-- The inverse-determinant sign is exposed in the precise logarithmic map
norm obligation. This is a scalar equivalence, not an actual geometric
determinant-line isometry. -/
theorem zetaScaled_isometry_iff_log_ratio
    {eigenvalue : ι → ℝ} {S : SpectralControl eigenvalue}
    {E : TwoTermExpansion eigenvalue} (Z : ZetaContinuation S E) {sourceNorm targetNorm : ℝ}
    (hs : 0 < sourceNorm) (ht : 0 < targetNorm) {mapMultiplier : ℂ}
    (hm : mapMultiplier ≠ 0) :
    ‖mapMultiplier‖ * targetNorm = zetaScaledNorm Z sourceNorm ↔
      Real.log (‖mapMultiplier‖ * targetNorm / sourceNorm) = -zetaLogNormCorrection Z := by
  constructor
  · intro h
    have hquot : ‖mapMultiplier‖ * targetNorm / sourceNorm =
        Real.exp (-zetaLogNormCorrection Z) := by
      apply (div_eq_iff hs.ne').2
      simpa only [zetaScaledNorm,mul_comm] using h
    rw [hquot,Real.log_exp]
  · intro h
    have hp : 0 < ‖mapMultiplier‖ * targetNorm / sourceNorm :=
      div_pos (mul_pos (norm_pos_iff.mpr hm) ht) hs
    have he := congrArg Real.exp h
    rw [Real.exp_log hp] at he
    have he' := (div_eq_iff hs.ne').1 he
    simpa only [zetaScaledNorm,mul_comm] using he'

end HeatZetaBridge

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance minimalHeatZetaPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance minimalHeatZetaIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H

/-- This record is constructed from actual accepted producers. It has no
supplied asymptotic, spectral summability, or heat-identification premise. -/
def complexFibreIntegratedHeatSpectralControl : HeatZetaBridge.SpectralControl eigenvalue where
  eigenvalue_nonneg := complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg C σ hSmooth L P A H
  heat_summable := fun t ht =>
    (complexFibreIntegratedHeatReal_spectral_summable_and_bound C σ hSmooth L P A H ht).1
  time := 2 * τ
  time_pos := mul_pos (by norm_num) (complexFibreFrozenResidualResolventTime_pos C σ hSmooth L P A H)
  growth := complexFibreIntegratedHeatSpectralGrowthConstant C σ hSmooth L P A H
  growth_nonneg := complexFibreIntegratedHeatSpectralGrowthConstant_nonneg C σ hSmooth L P A H
  trace_le := fun t ht htτ =>
    complexFibreIntegratedHeatReal_spectral_sum_le_inverseTime C σ hSmooth L P A H ht htτ

theorem complexFibreIntegratedHeatSpectralControl_diagonal {t : ℝ}
    (ht : 0 < t) (htτ : t ≤ τ) :
    (HeatZetaBridge.spectralTrace eigenvalue t : ℂ) =
      ∑ i : P.frames, ∫ z : ℂ,
        complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H t (i,z) (i,z) :=
  complexFibreIntegratedHeatReal_spectral_sum_chart_diagonal C σ hSmooth L P A H ht htτ

theorem complexFibreIntegratedHeatSpectralControl_zeroModes_finite :
    Finite (HeatZetaBridge.ZeroIndex eigenvalue) :=
  (complexFibreIntegratedHeatSpectralControl C σ hSmooth L P A H).zeroIndex_finite

theorem complexFibreIntegratedHeatSpectralControl_trace_split {t : ℝ} (ht : 0 < t) :
    HeatZetaBridge.spectralTrace eigenvalue t =
      (Nat.card (HeatZetaBridge.ZeroIndex eigenvalue) : ℝ) +
      ∑' i : HeatZetaBridge.PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val) :=
  (complexFibreIntegratedHeatSpectralControl C σ hSmooth L P A H).trace_eq_zeroModes_add_positive ht

end ArithCoh.Archimedean
