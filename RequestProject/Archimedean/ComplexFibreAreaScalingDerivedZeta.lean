module

public import RequestProject.Archimedean.HeatDerivedSpectralScaling
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatZetaContinuation

/-!
# M2: constructed scaled spectral zeta from ACTUAL original geometric data

The original geometric curve already supplies a spectral control and a
two-term heat trace expansion with their full spectral index. We transport
those exact objects by the positive scalar 1/c, retaining zero modes.

The resulting zeta continuation and determinant ratio are derived, not
supplied as new structures or assumptions. The eigenvalue family is
\`i ↦ ev_A(i)/c\`. Identifying that SAME family with the literal
\`T_(cA)* T_(cA)\` is a separate domain-exact geometric eigenbasis gate;
this file does not substitute a modeled eigenvalue sequence for that
theorem, nor does it claim a Quillen-metric isometry.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance derivedScaledZetaPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "ev" =>
  complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "S" => complexFibreIntegratedHeatSpectralControl C σ hSmooth L P A H
local notation "E" => complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H

/-- Positivity comes only from the true positive geometric density scale. -/
theorem complexFibreAreaScaleInv_pos (hc : 0 < c) : 0 < c⁻¹ := inv_pos.mpr hc

/-- True rescaled spectral control on the original actual eigenbasis index.
The complete heat bound, growth cutoff, and summability follow from S. -/
def complexFibreAreaScaleDerivedSpectralControl :
    HeatZetaBridge.SpectralControl (fun i => c⁻¹ * ev i) :=
  HeatZetaBridge.spectralControl_mul S c⁻¹ (complexFibreAreaScaleInv_pos c hc)

/-- True two-term heat expansion for the scaled ORIGINAL spectral family.
The leading coefficient and remainder constants are transported exactly. -/
def complexFibreAreaScaleDerivedTwoTermExpansion :
    HeatZetaBridge.TwoTermExpansion (fun i => c⁻¹ * ev i) :=
  HeatZetaBridge.twoTermExpansion_mul E c⁻¹ (complexFibreAreaScaleInv_pos c hc)

/-- The full constructed zeta continuation of the rescaled original
geometric eigenfamily, with its zero eigenvalue count retained. -/
def complexFibreAreaScaleDerivedZetaContinuation :
    HeatZetaBridge.ZetaContinuation
      (complexFibreAreaScaleDerivedSpectralControl C σ hSmooth L P A H c hc)
      (complexFibreAreaScaleDerivedTwoTermExpansion C σ hSmooth L P A H c hc) :=
  HeatZetaBridge.constructedZetaContinuation _ _

/-- Genuine analytic zeta-derivative law of the constructed scaled
spectral family; no auxiliary scaled heat/zeta hypotheses appear. -/
theorem complexFibreAreaScaleDerivedZeta_deriv_zero :
    deriv (complexFibreAreaScaleDerivedZetaContinuation
      C σ hSmooth L P A H c hc).zeta 0 =
      deriv (complexFibreIntegratedHeatZetaContinuation C σ hSmooth L P A H).zeta 0 -
      (Real.log c⁻¹ : ℂ) *
        (complexFibreIntegratedHeatZetaContinuation C σ hSmooth L P A H).zeta 0 := by
  exact HeatZetaBridge.constructedZetaContinuation_mul_deriv_zero
    S E c⁻¹ (complexFibreAreaScaleInv_pos c hc)

/-- The corresponding POSITIVE SPECTRAL determinant ratio of the
constructed scaled original eigenfamily. This is not, by itself, a
geometric Quillen norm or a determinant-line isometry. -/
theorem complexFibreAreaScaleDerivedSpectralDeterminant_ratio :
    HeatZetaBridge.constructedZetaDeterminant
      (complexFibreAreaScaleDerivedSpectralControl C σ hSmooth L P A H c hc)
      (complexFibreAreaScaleDerivedTwoTermExpansion C σ hSmooth L P A H c hc) /
    HeatZetaBridge.constructedZetaDeterminant S E =
      (c⁻¹) ^ ((E).constantTerm -
        (Nat.card (HeatZetaBridge.ZeroIndex ev) : ℝ)) := by
  exact HeatZetaBridge.constructedZetaDeterminant_mul_ratio
    S E c⁻¹ (complexFibreAreaScaleInv_pos c hc)

end ArithCoh.Archimedean
