module

public import RequestProject.Archimedean.HeatTwoTermZetaDerivative
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatZetaContinuation

/-! The regularized determinant of the actual degree-zero Laplacian.
Its logarithm is the negative of a convergent finite-part heat integral
with explicit cutoff and Euler-constant terms. The derivative at zero is
proved real before identifying the real determinant with the complex
exponential. No Quillen metric or determinant-of-cohomology identification
is claimed. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

open scoped Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local notation "eigenvalue" =>
  complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H
local notation "S" => complexFibreIntegratedHeatSpectralControl 𝔛 P A H
local notation "E" => complexFibreIntegratedHeatTwoTermExpansion 𝔛 P A H
local notation "Z" => complexFibreIntegratedHeatZetaContinuation 𝔛 P A H
local notation "ζ" => complexFibreIntegratedSpectralZeta 𝔛 P A H

theorem complexFibreIntegratedSpectralZeta_deriv_zero :
    deriv ζ 0 = (HeatZetaBridge.twoTermZetaDerivativeValue eigenvalue E (E).time : ℂ) :=
  HeatZetaBridge.constructedZetaContinuation_deriv_zero S E

theorem complexFibreIntegratedSpectralZeta_deriv_zero_im :
    (deriv ζ 0).im = 0 := by
  rw [complexFibreIntegratedSpectralZeta_deriv_zero]
  rfl

/-- A determinant of the constructed degree-zero operator, with all zero modes omitted. -/
def complexFibreIntegratedZetaDeterminant : ℝ := Real.exp (-(deriv ζ 0).re)

theorem complexFibreIntegratedZetaDeterminant_pos :
    0 < complexFibreIntegratedZetaDeterminant 𝔛 P A H :=
  Real.exp_pos _

theorem complexFibreIntegratedZetaDeterminant_log :
    Real.log (complexFibreIntegratedZetaDeterminant 𝔛 P A H) =
      -(deriv ζ 0).re := Real.log_exp _

/-- The real definition is the actual complex zeta exponential, since its exponent is real. -/
theorem complexFibreIntegratedZetaDeterminant_ofReal :
    (complexFibreIntegratedZetaDeterminant 𝔛 P A H : ℂ) =
      Complex.exp (-(deriv ζ 0)) := by
  rw [complexFibreIntegratedZetaDeterminant,
    complexFibreIntegratedSpectralZeta_deriv_zero]
  simp only [Complex.ofReal_re, Complex.ofReal_exp, Complex.ofReal_neg]

theorem complexFibreIntegratedZetaDeterminant_log_finitePart :
    Real.log (complexFibreIntegratedZetaDeterminant 𝔛 P A H) =
      -HeatZetaBridge.twoTermZetaDerivativeValue eigenvalue E (E).time := by
  rw [complexFibreIntegratedZetaDeterminant_log,
    complexFibreIntegratedSpectralZeta_deriv_zero]
  rfl

/-- The existing single-determinant norm correction is half the actual log determinant.
This identifies its spectral content, without asserting a geometric Quillen normalization. -/
theorem complexFibreIntegratedZetaLogNormCorrection_eq_half_logDet :
    HeatZetaBridge.zetaLogNormCorrection Z =
      Real.log (complexFibreIntegratedZetaDeterminant 𝔛 P A H) / 2 := by
  rw [complexFibreIntegratedZetaDeterminant_log]
  rfl

end ArithCoh.Archimedean.AtlasPort