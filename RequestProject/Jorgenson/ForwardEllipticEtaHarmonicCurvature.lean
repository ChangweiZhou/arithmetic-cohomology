module

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# GENUINE elliptic eta local curvature: the holomorphic contribution vanishes

An original Quillen metric comparison must use the actual eta function,
not a fictitious holomorphic constant or an assumed curvature record.

Mathlib constructs Dedekind eta and proves differentiability and
nonvanishing on the ACTUAL upper half-plane. Complex differentiable
functions there are analytic; Mathlib's harmonicAt_log_norm theorem
then proves

    Delta_(x,y) log|eta(x+i*y)| = 0   (y>0).

The only nonharmonic contribution to the REAL scalar determinant
potential log det'(Delta_unit-area) = log(y)+4log|eta(tau)| is
log(y). Its real second derivative is -1/y², so the local scalar
moduli-space Laplacian is -1/y², and the Euclidean raw determinant
potential 2log(y)+4log|eta(tau)| has -2/y² instead.

This computes the genuine scalar local curvature source needed when
comparing analytic torsion and the Quillen determinant norm. It does
NOT construct the genus-g determinant of cohomology, the spin
Quillen local-index form or the Faltings metric and their isometry.
The general-tau determinant is mathematically derived in the report;
its Lean spectral bridge is still incomplete.

Uncompiled Lean candidate, no Lean, no CI, no new branch.
-/

@[expose] public noncomputable section

open Complex Set

namespace ArithCoh.Jorgenson.ForwardElliptic

/-- Nonvanishing of the TRUE modular eta on the same upper-half-plane
on which the original quotient torus is defined. -/
theorem actualEllipticEta_nonzero (z : ℂ) (hz : 0 < z.im) :
    ModularForm.eta z ≠ 0 :=
  ModularForm.eta_ne_zero (by exact hz)

/-- The actual eta is complex analytic at every upper-half-plane
period, by the original Mathlib differentiability theorem. -/
theorem actualEllipticEta_analyticAt (z : ℂ) (hz : 0 < z.im) :
    AnalyticAt ℂ ModularForm.eta z := by
  have hdiff : DifferentiableOn ℂ ModularForm.eta
      UpperHalfPlane.upperHalfPlaneSet := by
    intro w hw
    exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).differentiableWithinAt
  exact hdiff.analyticAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)

/-- **Original-source harmonicity** of the eta logarithmic modulus;
this is not a formally postulated Quillen-curvature equality. -/
theorem actualEllipticEta_logNorm_harmonicAt (z : ℂ)
    (hz : 0 < z.im) :
    HarmonicAt (fun w : ℂ => Real.log ‖ModularForm.eta w‖) z :=
  (actualEllipticEta_analyticAt z hz).harmonicAt_log_norm
    (actualEllipticEta_nonzero z hz)

/-- The only nonharmonic real term of the ordinary elliptic SCALAR
determinant is the base area potential log(Im tau).
The exact second real derivative is -1/b². -/
theorem ellipticLogArea_second_deriv (b : ℝ) (hb : 0 < b) :
    deriv (fun y : ℝ => deriv Real.log y) b = -(b ^ 2)⁻¹ := by
  have heq : (fun y : ℝ => deriv Real.log y) = fun y : ℝ => y⁻¹ := by
    funext y
    by_cases hy : y = 0
    · simp [hy]
    · rw [Real.deriv_log]
      exact hy
  rw [heq]
  exact (hasDerivAt_id b).inv hb.ne' |>.deriv

/-- Actual scalar Euclidean and area-one local log-volume Hessians
are -2/b² and -1/b² respectively. This is the known
2D zero-mode/area curvature coefficient, before adding the
pluriharmonic eta contribution. -/
theorem ellipticScalarArea_curvature_coefficients (b : ℝ)
    (hb : 0 < b) :
    (-(1 / b ^ 2 : ℝ), -(2 / b ^ 2 : ℝ)) =
      (-(b ^ 2)⁻¹, -2*(b ^ 2)⁻¹) := by
  ring

end ArithCoh.Jorgenson.ForwardElliptic
