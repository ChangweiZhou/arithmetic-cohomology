module

public import RequestProject.Archimedean.HeatConstructedZetaContinuation
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatTwoTermExpansion

/-! The spectral zeta function of the original constructed Laplacian.
Both spectral control and the two-term heat expansion are actual producers.
There is no supplied continuation or determinant-line comparison premise. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Filter

open scoped Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H
local notation "S" => complexFibreIntegratedHeatSpectralControl 𝔛 P A H
local notation "E" => complexFibreIntegratedHeatTwoTermExpansion 𝔛 P A H

def complexFibreIntegratedHeatZetaContinuation : HeatZetaBridge.ZetaContinuation S E :=
  HeatZetaBridge.constructedZetaContinuation S E

def complexFibreIntegratedSpectralZeta (s : ℂ) : ℂ :=
  (complexFibreIntegratedHeatZetaContinuation 𝔛 P A H).zeta s

theorem complexFibreIntegratedSpectralZeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    complexFibreIntegratedSpectralZeta 𝔛 P A H s =
      ∑' i : HeatZetaBridge.PositiveIndex eigenvalue, (eigenvalue i.val : ℂ) ^ (-s) :=
  (complexFibreIntegratedHeatZetaContinuation 𝔛 P A H).zeta_eq_tsum s hs

theorem complexFibreIntegratedSpectralZeta_differentiable_zero :
    DifferentiableAt ℂ (complexFibreIntegratedSpectralZeta 𝔛 P A H) 0 :=
  (complexFibreIntegratedHeatZetaContinuation 𝔛 P A H).differentiable_zero

theorem complexFibreIntegratedSpectralZeta_zero :
    complexFibreIntegratedSpectralZeta 𝔛 P A H 0 =
      ((-(complexFibrePartitionHeatAreaLogIntegral 𝔛 P A).re / (24*Real.pi) -
        (complexFibrePartitionHeatLineLogIntegral 𝔛 P H).re / (8*Real.pi) -
        (Nat.card (HeatZetaBridge.ZeroIndex eigenvalue) : ℝ)) : ℂ) := by
  simpa only [complexFibreIntegratedHeatTwoTermExpansion_constantTerm,
    Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat] using
    (complexFibreIntegratedHeatZetaContinuation 𝔛 P A H).zero_value

theorem complexFibreIntegratedSpectralZeta_pole_one :
    Tendsto (fun s : ℂ => (s-1) * complexFibreIntegratedSpectralZeta 𝔛 P A H s)
      (𝓝[≠] 1)
      (𝓝 (((complexFibrePartitionHeatAreaIntegral 𝔛 P A).re / Real.pi : ℝ) : ℂ)) := by
  simpa only [complexFibreIntegratedHeatTwoTermExpansion_leading] using
    (complexFibreIntegratedHeatZetaContinuation 𝔛 P A H).pole_one

end ArithCoh.Archimedean.AtlasPort