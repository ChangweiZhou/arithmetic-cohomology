module

public import RequestProject.Archimedean.HeatConstructedZetaScaling

/-! The determinant consequence of the constructed positive-spectrum scaling
law. Both actual spectral controls and both two-term expansions remain
explicit. This is a spectral determinant statement, with no geometric metric
rescaling or Quillen normalization asserted. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.HeatZetaBridge

variable {ι : Type*} {eigenvalue scaledEigenvalue : ι → ℝ}

def constructedZetaDeterminant (S : SpectralControl eigenvalue)
    (E : TwoTermExpansion eigenvalue) : ℝ :=
  Real.exp (-(deriv (constructedZetaContinuation S E).zeta 0).re)

theorem constructedZetaDeterminant_pos (S : SpectralControl eigenvalue)
    (E : TwoTermExpansion eigenvalue) : 0 < constructedZetaDeterminant S E :=
  Real.exp_pos _

theorem constructedZetaDeterminant_log (S : SpectralControl eigenvalue)
    (E : TwoTermExpansion eigenvalue) :
    Real.log (constructedZetaDeterminant S E) =
      -(deriv (constructedZetaContinuation S E).zeta 0).re := Real.log_exp _

theorem constructedZetaDeterminant_log_scaling
    (S : SpectralControl eigenvalue) (T : SpectralControl scaledEigenvalue)
    (E : TwoTermExpansion eigenvalue) (F : TwoTermExpansion scaledEigenvalue)
    {c : ℝ} (hc : 0 < c) (hscale : ∀ i, scaledEigenvalue i = c * eigenvalue i) :
    Real.log (constructedZetaDeterminant T F) =
      Real.log (constructedZetaDeterminant S E) +
        ((constructedZetaContinuation S E).zeta 0).re * Real.log c := by
  rw [constructedZetaDeterminant_log, constructedZetaDeterminant_log,
    constructedZetaContinuation_scaling_deriv_zero S T E F hc hscale]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

theorem constructedZetaDeterminant_log_scaling_expansion
    (S : SpectralControl eigenvalue) (T : SpectralControl scaledEigenvalue)
    (E : TwoTermExpansion eigenvalue) (F : TwoTermExpansion scaledEigenvalue)
    {c : ℝ} (hc : 0 < c) (hscale : ∀ i, scaledEigenvalue i = c * eigenvalue i) :
    Real.log (constructedZetaDeterminant T F) =
      Real.log (constructedZetaDeterminant S E) +
        (E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) * Real.log c := by
  rw [constructedZetaDeterminant_log_scaling S T E F hc hscale,
    (constructedZetaContinuation S E).zero_value]
  simp only [Complex.sub_re, Complex.ofReal_re]

theorem constructedZetaDeterminant_ratio_scaling
    (S : SpectralControl eigenvalue) (T : SpectralControl scaledEigenvalue)
    (E : TwoTermExpansion eigenvalue) (F : TwoTermExpansion scaledEigenvalue)
    {c : ℝ} (hc : 0 < c) (hscale : ∀ i, scaledEigenvalue i = c * eigenvalue i) :
    constructedZetaDeterminant T F / constructedZetaDeterminant S E =
      c ^ (E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) := by
  have h := constructedZetaDeterminant_log_scaling_expansion S T E F hc hscale
  simp only [constructedZetaDeterminant, Real.log_exp] at h
  rw [constructedZetaDeterminant, constructedZetaDeterminant, ← Real.exp_sub,
    Real.rpow_def_of_pos hc]
  congr 1
  rw [h]
  ring

theorem constructedZetaDeterminant_ratio_pos
    (S : SpectralControl eigenvalue) (T : SpectralControl scaledEigenvalue)
    (E : TwoTermExpansion eigenvalue) (F : TwoTermExpansion scaledEigenvalue) :
    0 < constructedZetaDeterminant T F / constructedZetaDeterminant S E :=
  div_pos (constructedZetaDeterminant_pos T F) (constructedZetaDeterminant_pos S E)

end ArithCoh.Archimedean.HeatZetaBridge
