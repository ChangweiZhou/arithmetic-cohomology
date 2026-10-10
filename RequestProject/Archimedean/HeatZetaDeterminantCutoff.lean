module

public import RequestProject.Archimedean.ComplexFibreIntegratedZetaDeterminant
public import RequestProject.Archimedean.HeatTwoTermZetaCutoffIndependence

/-! The finite-part determinant formula is independent of every admissible
heat cutoff. This removes the chosen time from its spectral normalization. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean
namespace HeatZetaBridge

variable {ι : Type*} {eigenvalue : ι → ℝ}

theorem SpectralControl.twoTermZetaDerivativeValue_cutoff_independent
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a b : ℝ} (ha : 0 < a) (haE : a ≤ E.time) (hb : 0 < b) (hbE : b ≤ E.time) :
    twoTermZetaDerivativeValue eigenvalue E a = twoTermZetaDerivativeValue eigenvalue E b := by
  have h := S.twoTermMellinZeta_cutoff_deriv_zero E ha haE hb hbE
  rw [S.twoTermMellinZeta_deriv_zero E ha haE,
    S.twoTermMellinZeta_deriv_zero E hb hbE] at h
  exact Complex.ofReal_injective h

theorem SpectralControl.twoTermHeatFinitePart_normalization_independent
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a b : ℝ} (ha : 0 < a) (haE : a ≤ E.time) (hb : 0 < b) (hbE : b ≤ E.time) :
    twoTermHeatFinitePartIntegral eigenvalue E a +
        (E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) * Real.log a - E.leading / a =
      twoTermHeatFinitePartIntegral eigenvalue E b +
        (E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) * Real.log b - E.leading / b := by
  have h := S.twoTermZetaDerivativeValue_cutoff_independent E ha haE hb hbE
  exact add_right_cancel h

end HeatZetaBridge

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance determinantCutoffPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "S" => complexFibreIntegratedHeatSpectralControl C σ hSmooth L P A H
local notation "E" => complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H

theorem complexFibreIntegratedZetaDeterminant_log_finitePart_cutoff
    {a : ℝ} (ha : 0 < a) (haE : a ≤ (E).time) :
    Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H) =
      -HeatZetaBridge.twoTermZetaDerivativeValue eigenvalue E a := by
  rw [complexFibreIntegratedZetaDeterminant_log_finitePart]
  rw [(S).twoTermZetaDerivativeValue_cutoff_independent E (E).time_pos le_rfl ha haE]

end ArithCoh.Archimedean
