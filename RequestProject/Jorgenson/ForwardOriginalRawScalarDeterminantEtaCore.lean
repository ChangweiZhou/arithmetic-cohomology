module

public import RequestProject.Jorgenson.ForwardOriginalRawScalarZetaDerivativeCore
public import RequestProject.Jorgenson.ForwardOriginalEllipticComplexLambertEtaCore
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Original raw scalar determinant definition and its derived eta formula.
Validation is recorded separately. The literal heat-zeta derivative determines the value; no eta-valued determinant is defined as input. -/

@[expose] public noncomputable section

open Complex Set MeasureTheory Filter
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta

/-- Literal scalar determinant from the actual base heat zeta. -/
def originalEllipticScalarDeterminant (a b : ℝ) (hb : 0 < b) : ℂ :=
  Complex.exp (-deriv (originalEllipticScalarZeta a b hb) 0)

end ArithCoh.Jorgenson.ForwardFlatTorus

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardFlatTorus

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
  have hp := ArithCoh.Jorgenson.ForwardKronecker.eta_norm_eq_exp_log_product
      (originalEllipticUpperPeriod a b hb)
  simp only [originalEllipticUpperPeriod, UpperHalfPlane.coe_mk] at hp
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
  have hcast :
      2 * (((Real.log b : ℝ) : ℂ)) +
        4 * (((Real.log ‖ModularForm.eta (originalEllipticTau a b)‖ : ℝ) : ℂ)) =
      ((2 * Real.log b + 4 * Real.log ‖ModularForm.eta (originalEllipticTau a b)‖ : ℝ) : ℂ) := by
    push_cast <;> rfl
  rw [hcast, ← Complex.ofReal_exp, Real.exp_add, hB, hEta]

end ArithCoh.Jorgenson.ForwardElliptic
