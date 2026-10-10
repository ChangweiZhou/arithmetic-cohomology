module

public import RequestProject.Archimedean.HeatConstructedZetaContinuation
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatTwoTermExpansion

/-! The spectral zeta function of the original constructed Laplacian.
Both spectral control and the two-term heat expansion are actual producers.
There is no supplied continuation or determinant-line comparison premise. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedHeatZetaPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "S" => complexFibreIntegratedHeatSpectralControl C σ hSmooth L P A H
local notation "E" => complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H

def complexFibreIntegratedHeatZetaContinuation : HeatZetaBridge.ZetaContinuation S E :=
  HeatZetaBridge.constructedZetaContinuation S E

def complexFibreIntegratedSpectralZeta (s : ℂ) : ℂ :=
  (complexFibreIntegratedHeatZetaContinuation C σ hSmooth L P A H).zeta s

theorem complexFibreIntegratedSpectralZeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    complexFibreIntegratedSpectralZeta C σ hSmooth L P A H s =
      ∑' i : HeatZetaBridge.PositiveIndex eigenvalue, (eigenvalue i.val : ℂ) ^ (-s) :=
  (complexFibreIntegratedHeatZetaContinuation C σ hSmooth L P A H).zeta_eq_tsum s hs

theorem complexFibreIntegratedSpectralZeta_differentiable_zero :
    DifferentiableAt ℂ (complexFibreIntegratedSpectralZeta C σ hSmooth L P A H) 0 :=
  (complexFibreIntegratedHeatZetaContinuation C σ hSmooth L P A H).differentiable_zero

theorem complexFibreIntegratedSpectralZeta_zero :
    complexFibreIntegratedSpectralZeta C σ hSmooth L P A H 0 =
      ((-(complexFibrePartitionHeatAreaLogIntegral C σ hSmooth L P A).re / (24*Real.pi) -
        (complexFibrePartitionHeatLineLogIntegral C σ hSmooth L P H).re / (8*Real.pi) -
        (Nat.card (HeatZetaBridge.ZeroIndex eigenvalue) : ℝ)) : ℂ) := by
  simpa only [complexFibreIntegratedHeatTwoTermExpansion_constantTerm,
    Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat] using
    (complexFibreIntegratedHeatZetaContinuation C σ hSmooth L P A H).zero_value

theorem complexFibreIntegratedSpectralZeta_pole_one :
    Tendsto (fun s : ℂ => (s-1) * complexFibreIntegratedSpectralZeta C σ hSmooth L P A H s)
      (𝓝[≠] 1)
      (𝓝 (((complexFibrePartitionHeatAreaIntegral C σ hSmooth L P A).re / Real.pi : ℝ) : ℂ)) := by
  simpa only [complexFibreIntegratedHeatTwoTermExpansion_leading] using
    (complexFibreIntegratedHeatZetaContinuation C σ hSmooth L P A H).pole_one

end ArithCoh.Archimedean
