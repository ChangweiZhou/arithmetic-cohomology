module

public import RequestProject.Jorgenson.ForwardScalarSpectralAreaNormalization
public import RequestProject.Jorgenson.ForwardSpinCoverDeterminantRatio
public import RequestProject.Jorgenson.ForwardOriginalRawScalarDeterminantEtaCore
public import RequestProject.Jorgenson.ForwardOriginalEllipticScalarZetaMellinCore

/-!
# Arakelov (area-one) normalization of the checked torus determinant

The checked raw endpoint `originalEllipticScalarDeterminant_eq_eta` is for
the flat torus C/(Z+τZ), τ = a+ib, with the Euclidean metric |dz|² of
area b and raw spectrum 4π²b⁻²|mτ-n|²:

  Det*Δ_raw = b² |η(τ)|⁴.

For g = 1 the Arakelov metric is the flat metric of area one, |dz|²/b.
Its Laplacian is Δ_Ar = b·Δ_raw, so its positive spectrum is b·λ_k and
its zeta function is b^{-s} ζ_raw(s). This module proves:

* ζ_raw(0) = -1 (from the literal heat-zeta definition);
* Δ_Ar has the Dirichlet series Σ (b λ_k)^{-s} on Re s > 1;
* Det*Δ_Ar = b^{ζ_raw(0)} Det*Δ_raw = b |η(τ)|⁴ = ‖η‖⁴
  (the Petersson norm ‖η‖ = b^{1/4}|η|);
* λ(M) := Det*Δ_Ar / (A(M) det Im Ω) = |η(τ)|⁴ with A(M) = 1 and
  det Im Ω = b, the genus-one value used in Wentworth's addendum.

This is the rescaling action of DRR_JORGENSON_CONVENTION_RECONCILIATION
§3.4. No Quillen-metric or Dolbeault (factor 2) comparison is made here.
-/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta

/-- ζ_raw(0) = -1, read off the literal heat-zeta definition. -/
theorem originalEllipticScalarZeta_zero (a b : ℝ) (hb : 0 < b) :
    originalEllipticScalarZeta a b hb 0 = -1 := by
  simp [originalEllipticScalarZeta, Complex.Gamma_one]

/-- The zeta function of the Arakelov (area-one) Laplacian b·Δ_raw. -/
def arakelovEllipticScalarZeta (a b : ℝ) (hb : 0 < b) : ℂ → ℂ :=
  scalarRescaledZeta b (originalEllipticScalarZeta a b hb)

/-- The Arakelov zeta is the Dirichlet series of the rescaled
spectrum b·λ_k on its convergence half-plane. -/
theorem arakelovEllipticScalarZeta_eq_dirichlet (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : 1 < s.re) :
    arakelovEllipticScalarZeta a b hb s =
      ∑' k : PositiveIndex (spinHalfIndexEigenvalue a b false false),
        ((b * spinHalfIndexEigenvalue a b false false k.val : ℝ) : ℂ) ^ (-s) := by
  unfold arakelovEllipticScalarZeta scalarRescaledZeta
  rw [originalEllipticScalarZeta_eq_positiveDirichlet a b hb hs, ← tsum_mul_left]
  congr 1
  funext k
  have hlam : 0 ≤ spinHalfIndexEigenvalue a b false false k.val :=
    (originalSpinSpectralControl a b hb false false).eigenvalue_nonneg k.val
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hb.le hlam]

/-- Arakelov determinant Det*Δ_Ar = exp(-ζ_Ar'(0)). -/
def arakelovEllipticScalarDeterminant (a b : ℝ) (hb : 0 < b) : ℂ :=
  originalScalarZetaDeterminant (arakelovEllipticScalarZeta a b hb)

/-- MAIN: Det*Δ_Ar = b |η(τ)|⁴. -/
theorem arakelovEllipticScalarDeterminant_eq_eta (a b : ℝ) (hb : 0 < b) :
    arakelovEllipticScalarDeterminant a b hb =
      ((b * ‖ModularForm.eta (originalEllipticTau a b)‖ ^ 4 : ℝ) : ℂ) := by
  unfold arakelovEllipticScalarDeterminant arakelovEllipticScalarZeta
  rw [originalScalarZetaDeterminant_scale b hb _
    (originalEllipticScalarZeta_differentiableAt_zero a b hb)
    (originalEllipticScalarZeta_zero a b hb)]
  have h := originalEllipticScalarDeterminant_eq_eta a b hb
  unfold originalEllipticScalarDeterminant at h
  unfold originalScalarZetaDeterminant
  rw [h]
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  push_cast
  field_simp

/-- The Petersson-norm form ‖η‖⁴ = (b^{1/4}|η|)⁴. -/
theorem arakelovEllipticScalarDeterminant_eq_petersson (a b : ℝ) (hb : 0 < b) :
    arakelovEllipticScalarDeterminant a b hb =
      (((b ^ ((1 : ℝ) / 4) * ‖ModularForm.eta (originalEllipticTau a b)‖) ^ 4 : ℝ) : ℂ) := by
  rw [arakelovEllipticScalarDeterminant_eq_eta, mul_pow,
    ← Real.rpow_natCast (b ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hb.le]
  norm_num

/-- Genus-one λ(M) := Det*Δ_Ar / (A(M) · det Im Ω), with A(M) = 1 and
det Im Ω = Im τ = b. -/
def genusOneFaltingsLambda (a b : ℝ) (hb : 0 < b) : ℂ :=
  arakelovEllipticScalarDeterminant a b hb / ((1 : ℂ) * (b : ℂ))

/-- λ(M) = |η(τ)|⁴ in genus one. -/
theorem genusOneFaltingsLambda_eq (a b : ℝ) (hb : 0 < b) :
    genusOneFaltingsLambda a b hb =
      ((‖ModularForm.eta (originalEllipticTau a b)‖ ^ 4 : ℝ) : ℂ) := by
  unfold genusOneFaltingsLambda
  rw [arakelovEllipticScalarDeterminant_eq_eta]
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  push_cast
  field_simp

end ArithCoh.Jorgenson.ForwardElliptic
