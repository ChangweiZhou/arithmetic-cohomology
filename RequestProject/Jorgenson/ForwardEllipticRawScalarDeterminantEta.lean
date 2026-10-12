module

public import RequestProject.Jorgenson.ForwardEllipticPoleClearedContinuation
public import RequestProject.Jorgenson.ForwardEllipticAreaOneZetaDerivative
public import RequestProject.Jorgenson.ForwardEllipticComplexLambertEta
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Genuine original RAW Euclidean torus zeta derivative and eta determinant

This module closes the true analytic comparison, rather than naming
the area-one theta determinant "the raw determinant":

* originalScalarZeta_eventuallyEq_scaledAreaAtZero identifies the
  INDEPENDENT raw HEAT-MELLIN continuation on an actual complex
  neighborhood of zero with b^s times the area-one theta continuation,
  through a holomorphic identity theorem on Re(s)>-1.
* The true scalar zero mode gives Z_raw(0)=Z_area(0)=-1.
* Differentiating the noncircular equality at zero gives

   Z_raw'(0) = Z_area'(0) - log b
             = -2 log b - 4 log |eta(a+i b)|.

Hence the actual original RAW scalar zeta determinant is

   det' Delta_raw = b²*|eta(a+i b)|^4.

This value is deduced from the independently constructed original
raw spectral zeta (not a freshly defined eta-valued scalar).
The L2 zero-mode norm and canonical spin/Quillen metric frame
remain independent later cuts J09/J10.

No Lean compilation/CI; source-level candidate, 2026-10-12.
-/

@[expose] public noncomputable section

open Complex Filter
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
      (fun s : ℂ => originalAreaOneZetaPrefactor s *
        originalAreaOneZetaNumerator a b hb s) =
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

/-- The exact original raw Euclidean scalar determinant is
the exponential of a DERIVED log expression. All factors arise
from actual positive eigenvalues and analytic continuation. -/
theorem originalEllipticScalarDeterminant_eq_etaLog
    (a b : ℝ) (hb : 0 < b) :
    originalEllipticScalarDeterminant a b hb =
      Complex.exp
        (2 * (((Real.log b : ℝ) : ℂ)) +
         4 * (((Real.log
           ‖ModularForm.eta (originalEllipticTau a b)‖ : ℝ) : ℂ))) := by
  rw [originalEllipticScalarDeterminant,
    originalEllipticScalarZeta_deriv_zero_eta a b hb]
  congr 1
  ring

/-- Nonvanishing of the ACTUAL Mathlib Dedekind eta at the
original geometric period, from its genuine convergent
q-product; no nonvanishing assumption is passed in. -/
theorem originalEllipticEta_norm_pos
    (a b : ℝ) (hb : 0 < b) :
    0 < ‖ModularForm.eta (originalEllipticTau a b)‖ := by
  have hp := ArithCoh.Jorgenson.ForwardKronecker.
    eta_norm_eq_exp_log_product
      (originalEllipticUpperPeriod a b hb)
  rw [hp]
  exact Real.exp_pos _

/-- Converting the analytically derived exponential to its
concrete raw spectral determinant, with BOTH b powers and
the original eta norm. -/
theorem originalEllipticScalarDeterminant_eq_eta
    (a b : ℝ) (hb : 0 < b) :
    originalEllipticScalarDeterminant a b hb =
      (((b^2 * ‖ModularForm.eta (originalEllipticTau a b)‖^4
           : ℝ) : ℂ)) := by
  rw [originalEllipticScalarDeterminant_eq_etaLog a b hb]
  have hη : 0 < ‖ModularForm.eta (originalEllipticTau a b)‖ :=
    originalEllipticEta_norm_pos a b hb
  have hB : Real.exp (2*Real.log b) = b^2 := by
    calc
      Real.exp (2*Real.log b) =
          Real.exp (Real.log b + Real.log b) := by
            congr 1
            ring
      _ = Real.exp (Real.log b) * Real.exp (Real.log b) :=
        Real.exp_add _ _
      _ = b^2 := by rw [Real.exp_log hb]; ring
  have hEta : Real.exp
      (4*Real.log ‖ModularForm.eta (originalEllipticTau a b)‖) =
      ‖ModularForm.eta (originalEllipticTau a b)‖^4 := by
    let x : ℝ := ‖ModularForm.eta (originalEllipticTau a b)‖
    change Real.exp (4*Real.log x) = x^4
    calc
      Real.exp (4*Real.log x) =
          Real.exp (2*Real.log x + 2*Real.log x) := by
            congr 1
            ring
      _ = Real.exp (2*Real.log x) * Real.exp (2*Real.log x) :=
        Real.exp_add _ _
      _ = x^4 := by
        have hx2 : Real.exp (2*Real.log x) = x^2 := by
          rw [show 2*Real.log x =
            Real.log x+Real.log x by ring,
            Real.exp_add, Real.exp_log hη]
          ring
        rw [hx2]
        ring
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.exp_ofReal, Real.exp_add,hB,hEta]

end ArithCoh.Jorgenson.ForwardElliptic
