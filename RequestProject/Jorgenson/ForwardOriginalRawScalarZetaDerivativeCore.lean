module

public import RequestProject.Jorgenson.ForwardOriginalAuxiliaryZetaDerivativeCore
public import RequestProject.Jorgenson.ForwardOriginalEllipticNearZeroScalingCore
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring

/-! Original derivative transport through the already checked actual complex-neighborhood raw/auxiliary equality, preserving the b^s factor and raw normalization.
Validation is recorded separately. Original area-one names refer to auxiliary analytic normalization; no new geometric metric is introduced. -/

@[expose] public noncomputable section

open Complex Filter Set
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardFlatTorus

/-- The area-one zeta is holomorphic at zero by the ACTUAL
Gamma/Mellin numerator and prefactor derivatives. -/
theorem originalAreaOneZeta_differentiableAt_zero
    (a b : ℝ) (hb : 0 < b) :
    DifferentiableAt ℂ (originalAreaOneRegularizedZeta a b hb) 0 := by
  have h := originalAreaOneZetaPrefactor_hasDerivAt_zero.mul
    (originalAreaOneZetaNumerator_hasDerivAt_zero a b hb)
  have hfun :
      (originalAreaOneZetaPrefactor *
        originalAreaOneZetaNumerator a b hb) =
      originalAreaOneRegularizedZeta a b hb := by
    funext s
    exact (originalAreaOneRegularizedZeta_eq_factorized a b hb s).symm
  rw [hfun] at h
  exact h.differentiableAt

/-- Differentiating the actual holomorphic metric power b^s
at zero produces log b. The positivity of b eliminates
all complex branch ambiguities. -/
theorem originalEllipticAreaPower_hasDerivAt_zero
    (b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun s : ℂ => (b : ℂ)^s)
      (Complex.log (b : ℂ)) 0 := by
  have hbase : (b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hb.ne'
  have h := (hasDerivAt_id (0 : ℂ)).const_cpow
    (c := (b : ℂ)) (Or.inl hbase)
  convert h using 1 <;> simp

/-- The independent raw heat scalar zeta and area-one theta
regularization have a PROVED derivative transport at zero.
The +log b correction to the raw determinant follows from
Z_area(0)=-1, rather than from a free scale-normalization record. -/
theorem originalEllipticScalarZeta_deriv_zero_fromArea
    (a b : ℝ) (hb : 0 < b) :
    deriv (originalEllipticScalarZeta a b hb) 0 =
      deriv (originalAreaOneRegularizedZeta a b hb) 0 -
        Complex.log (b : ℂ) := by
  have hevent := originalScalarZeta_eventuallyEq_scaledAreaAtZero
    a b hb
  have hA := (originalAreaOneZeta_differentiableAt_zero
    a b hb).hasDerivAt
  have hPow := originalEllipticAreaPower_hasDerivAt_zero b hb
  have hProduct := hPow.mul hA
  have hd := hProduct.deriv
  change deriv (fun s : ℂ => (b : ℂ)^s *
    originalAreaOneRegularizedZeta a b hb s) 0 = _ at hd
  have hEq := Filter.EventuallyEq.deriv_eq hevent
  rw [hEq,hd,originalAreaOneRegularizedZeta_zero]
  simp only [cpow_zero, one_mul, mul_neg, neg_mul, mul_one]
  ring

/-- Actual raw Fourier-Laplacian spectral zeta derivative:
NOT the independently invented area-one determinant value. -/
theorem originalEllipticScalarZeta_deriv_zero_eta
    (a b : ℝ) (hb : 0 < b) :
    deriv (originalEllipticScalarZeta a b hb) 0 =
      -2 * (((Real.log b : ℝ) : ℂ)) -
      4 * (((Real.log
        ‖ModularForm.eta (originalEllipticTau a b)‖ : ℝ) : ℂ)) := by
  rw [originalEllipticScalarZeta_deriv_zero_fromArea a b hb,
    originalAreaOneRegularizedZeta_deriv_zero_eta a b hb,
    ← Complex.ofReal_log hb.le]
  ring

end ArithCoh.Jorgenson.ForwardElliptic
