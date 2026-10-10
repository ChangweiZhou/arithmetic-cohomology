module

public import RequestProject.Archimedean.ComplexFibreIntegratedHeatZetaContinuation
public import RequestProject.Archimedean.ComplexFibreMinimalHeatZetaInterface

/-! Wire the constructed spectral zeta continuation of the original heat
Laplacian into the log-normalization slot `zetaLogNormCorrection`.
No continuation premise is supplied: every field of `ZetaContinuation`
comes from the constructor. The Bott-Chern / Quillen identification of
this correction with the determinant-line metric is not proved here. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.HeatZetaBridge
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance wiringZetaPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "S" => complexFibreIntegratedHeatSpectralControl C σ hSmooth L P A H
local notation "E" => complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H

/-- The log-normalization correction of the constructed continuation is the
real part of the negative half derivative at zero. -/
theorem integratedZetaLogNormCorrection_eq :
    zetaLogNormCorrection (complexFibreIntegratedHeatZetaContinuation C σ hSmooth L P A H) =
      -(deriv (complexFibreIntegratedSpectralZeta C σ hSmooth L P A H) 0).re / 2 := rfl

/-- The constructed continuation has the regular zero value of the heat expansion. -/
theorem integratedZetaZeroValue :
    (complexFibreIntegratedHeatZetaContinuation C σ hSmooth L P A H).zeta 0 =
      (((E).constantTerm - (Nat.card (ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue
        C σ hSmooth L P A H)) : ℝ)) : ℂ) :=
  (complexFibreIntegratedHeatZetaContinuation C σ hSmooth L P A H).zero_value

end ArithCoh.Archimedean
