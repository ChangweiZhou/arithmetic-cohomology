module

public import RequestProject.Archimedean.ComplexFibreIntegratedDeterminantAreaScaling
public import RequestProject.Archimedean.ComplexFibreIntegratedDeterminantSpectralNorm
public import RequestProject.Archimedean.ComplexFibreAreaScalingActualMellinDeterminant
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatZeroModes

/-! Constant-area scaling of the actual spectrally normalized determinant norm.

The canonical map is the genuine exterior/dual cohomology map. The actual
independent-index Mellin scaling theorem supplies the zeta derivative change.
The actual H0/harmonic isometry identifies its dimension with the removed
spectral zero modes. Their cancellation leaves exactly half the actual heat
constant coefficient times log c. No anomaly, GAGA, or Mumford comparison is
assumed or inferred from this constant-rescaling statement.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

private theorem log_power_exp_ratio {n : ℕ} {x r a b : ℝ}
    (hx : 0 < x) (hr : 0 < r) :
    Real.log ((r ^ n * x * Real.exp b) / (x * Real.exp a)) =
      (n : ℝ) * Real.log r + (b - a) := by
  have hp : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
  rw [Real.log_div (mul_ne_zero (mul_ne_zero hp hx.ne') (Real.exp_ne_zero b))
      (mul_ne_zero hx.ne' (Real.exp_ne_zero a)),
    Real.log_mul (mul_ne_zero hp hx.ne') (Real.exp_ne_zero b),
    Real.log_mul hx.ne' (Real.exp_ne_zero a),
    Real.log_mul hp hx.ne', Real.log_exp, Real.log_exp, Real.log_pow]
  ring

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedSpectralNormAreaScalingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "n0" => Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth L P A H)
local notation "ev" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "E" => complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H
local notation "zeta0" => complexFibreIntegratedSpectralZeta C σ hSmooth L P A H

/-- The actual removed spectral multiplicity is the dimension of original
Dolbeault H0, by the established H0/harmonic isometry. -/
theorem complexFibreIntegratedHeatZeroIndex_card_cohomologyH0 :
    Nat.card (HeatZetaBridge.ZeroIndex ev) = n0 :=
  (complexFibreIntegratedHeatZeroIndex_card_harmonicKernel C σ hSmooth L P A H).trans
    (complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H).toLinearEquiv.finrank_eq.symm

/-- The actual heat constant and original H0 dimension give the zeta value. -/
theorem complexFibreIntegratedSpectralZeta_zero_cohomologyH0 :
    zeta0 0 = (((E).constantTerm - (n0 : ℝ) : ℝ) : ℂ) := by
  rw [complexFibreIntegratedSpectralZeta_zero,
    complexFibreIntegratedHeatTwoTermExpansion_constantTerm,
    complexFibreIntegratedHeatZeroIndex_card_cohomologyH0]
  simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

variable (c : ℝ) (hc : 0 < c)

local notation "Ac" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "zetaC" => complexFibreIntegratedSpectralZeta C σ hSmooth L P Ac H
local notation "DetA" => ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H
local notation "e" => complexFibreIntegratedCohomologyDeterminantAreaScaleEquiv
  C σ hSmooth L P A H c hc
local notation "N0" => complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H
local notation "Nc" => complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P Ac H
local notation "Q0" => complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H
local notation "Qc" => complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P Ac H
local notation "s0" => complexFibreIntegratedCohomologySpectralLogScale C σ hSmooth L P A H
local notation "sc" => complexFibreIntegratedCohomologySpectralLogScale C σ hSmooth L P Ac H

/-- The actual degree-one spectral normalization changes by the derivative
law already proved for the independent geometric spectral families. -/
theorem complexFibreIntegratedCohomologySpectralLogScale_areaScale :
    sc - s0 = ((E).constantTerm - (n0 : ℝ)) * Real.log c / 2 := by
  have hd := congrArg Complex.re
    (complexFibreAreaScale_actual_spectralZeta_deriv_zero C σ hSmooth L P A H c hc)
  change (deriv zetaC 0).re = (deriv zeta0 0).re -
    ((Real.log c⁻¹ : ℂ) * zeta0 0).re at hd
  rw [complexFibreIntegratedSpectralZeta_zero_cohomologyH0] at hd
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Real.log_inv] at hd
  rw [complexFibreIntegratedCohomologySpectralLogScale_eq_deriv,
    complexFibreIntegratedCohomologySpectralLogScale_eq_deriv]
  simp only [complexFibreIntegratedFullOneSpectralZeta_eq_degreeZero]
  linarith

/-- The genuine H0 determinant contribution cancels all spectral zero modes.
Only the actual heat constant coefficient remains in the logarithmic ratio. -/
theorem complexFibreIntegratedCohomologySpectralNorm_areaScale_log_ratio
    {t : DetA} (ht : t ≠ 0) :
    Real.log (Qc (e t) / Q0 t) = (E).constantTerm * Real.log c / 2 := by
  have hn : N0 t ≠ 0 := fun hz => ht
    ((complexFibreIntegratedCohomologyDeterminantNorm_eq_zero C σ hSmooth L P A H t).mp hz)
  have hnpos : 0 < N0 t := lt_of_le_of_ne
    (complexFibreIntegratedCohomologyDeterminantNorm_nonneg C σ hSmooth L P A H t)
    hn.symm
  change Real.log ((Nc (e t) * Real.exp sc) / (N0 t * Real.exp s0)) = _
  rw [complexFibreIntegratedCohomologyDeterminantAreaScaleEquiv_norm,
    log_power_exp_ratio hnpos (Real.sqrt_pos.2 hc), Real.log_sqrt hc.le,
    complexFibreIntegratedCohomologySpectralLogScale_areaScale]
  ring

/-- Exact positive ratio on every nonzero vector of the genuine determinant
line, with exponent one half of the actual two-term heat constant. -/
theorem complexFibreIntegratedCohomologySpectralNorm_areaScale_ratio
    {t : DetA} (ht : t ≠ 0) :
    Qc (e t) / Q0 t = c ^ ((E).constantTerm / 2) := by
  have het : e t ≠ 0 := fun h => ht ((e).injective (h.trans (e).map_zero.symm))
  have hp : 0 < Qc (e t) / Q0 t := div_pos
    (complexFibreIntegratedCohomologySpectralNorm_pos C σ hSmooth L P Ac H het)
    (complexFibreIntegratedCohomologySpectralNorm_pos C σ hSmooth L P A H ht)
  have he := congrArg Real.exp
    (complexFibreIntegratedCohomologySpectralNorm_areaScale_log_ratio C σ hSmooth L P A H c hc ht)
  rw [Real.exp_log hp] at he
  calc
    Qc (e t) / Q0 t = Real.exp ((E).constantTerm * Real.log c / 2) := he
    _ = c ^ ((E).constantTerm / 2) := by
      rw [Real.rpow_def_of_pos hc]
      congr 1
      ring

end ArithCoh.Archimedean
