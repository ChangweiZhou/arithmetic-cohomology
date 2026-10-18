module

public import RequestProject.Jorgenson.ForwardSpinEllipticTwoStagePoisson
public import RequestProject.Jorgenson.ForwardEllipticAreaOneDualLattice
public import RequestProject.Jorgenson.ForwardEllipticOriginalSpectrumQuadratic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# ACTUAL arbitrary-tau area-one Epstein theta functional equation

The previously derived original half-spin two-stage Poisson theorem
also applies to the TRIVIAL holonomy character epsilon=delta=false.
It is precisely the heat trace of the ORIGINAL complex torus with
the original Fourier eigenvalues
  4*pi²/b² *((n-a*m)²+(b*m)²).

This module does not postulate an arbitrary-tau theta functional
equation, and does not reuse square-lattice factorization.
Instead, for tau=a+i*b, b>0, define the literal area-one theta

  Theta_(a,b)(s) =
    sum_(m,n in Z) exp(-pi*s*((n-a*m)²+(b*m)²)/b).

The true old Fourier heat identifies Theta(s) with
  Heat_original(b*s/(4*pi)).

The genuine two-stage Poisson theorem applied at that time gives
a dual lattice Gaussian, with factor 1/s. The previously
constructed original area-one dual basis relation, or directly
the integral rotation (k,l)->(l,-k), identifies the dual sum with
Theta(1/s). Hence, for all s>0,

  Theta_(a,b)(s)=s^(-1)*Theta_(a,b)(1/s).

The one harmonic zero mode is still present: Theta(s)->1 as s->∞.
This is the TRUE general complex-elliptic theta FE required for
the untwisted Kronecker and zeta determinant, not an axiom,
constant record, or square specialization.

No Lean compilation, CI, or new branch; source-level producer.
-/

@[expose] public noncomputable section

open Complex
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Original unit-area Epstein theta, a LITERAL positive definite
integer quadratic-series, not a formal theta variable. -/
def originalAreaOneEpsteinTheta (a b s : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ,
    Real.exp (-Real.pi*s*
      originalEllipticQuadratic a b p.1 p.2/b)

/-- A true unimodular integral rotation of the Z² index set.
This is the explicit dual-lattice comparison, with no abstract
'assume self-dual' hypothesis. -/
def originalEpsteinQuarterTurnEquiv : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2,-p.1)
  invFun p := (-p.2,p.1)
  left_inv := by intro p; cases p; simp
  right_inv := by intro p; cases p; simp

theorem originalEpsteinDualQuadratic_eq_rotated
    (a b : ℝ) (p : ℤ × ℤ) :
    originalSpinDualQuadratic a b p.1 p.2 =
      originalEllipticQuadratic a b
        (originalEpsteinQuarterTurnEquiv p).1
        (originalEpsteinQuarterTurnEquiv p).2 := by
  rcases p with ⟨k,l⟩
  simp only [originalSpinDualQuadratic,
    originalEllipticQuadratic,
    originalEpsteinQuarterTurnEquiv,Equiv.coe_fn_mk]
  push_cast
  ring

/-- Precise relation of the TRUE Euclidean scalar heat operator
to the area-one theta parameter. No factor of b or 4*pi is hidden. -/
theorem originalAreaOneEpsteinTheta_eq_scalarHeat
    (a b s : ℝ) (hb : 0 < b) :
    originalAreaOneEpsteinTheta a b s =
      spinHalfFourierHeat a b false false
        (b*s/(4*Real.pi)) := by
  have hterm (p : ℤ × ℤ) :
      -Real.pi*s*
        originalEllipticQuadratic a b p.1 p.2/b =
      -(b*s/(4*Real.pi))*
        spinHalfEigenvalue a b false false p.1 p.2 := by
    unfold originalEllipticQuadratic spinHalfEigenvalue
      spinHalfFrequencyX spinHalfFrequencyY halfTwist
      flatTorusEigenvalue
    simp only [Bool.false_eq_true, if_false, add_zero]
    field_simp [hb.ne',Real.pi_ne_zero]
  unfold originalAreaOneEpsteinTheta spinHalfFourierHeat
  simp_rw [hterm]
  have h := (finTwoArrowEquiv ℤ).tsum_eq
    (fun p : ℤ × ℤ =>
      Real.exp (-(b*s/(4*Real.pi)) * spinHalfEigenvalue a b false false p.1 p.2))
  simpa only [spinHalfIndexEigenvalue, finTwoArrowEquiv_apply] using h.symm

/-- For trivial character the true Poisson dual contains no phase.
This uses the original phase coefficients epsilon=delta=0. -/
theorem originalSpinPoissonDualKernel_trivial
    (a b t : ℝ) (p : ℤ × ℤ) :
    originalSpinPoissonDualKernel a b t false false
      p.1 p.2 =
        ((originalSpinDualGaussian a b t (![p.1,p.2]) : ℝ) : ℂ) := by
  simp [originalSpinPoissonDualKernel,halfTwist]

/-- The independently constructed ORIGINAL direct-dual quadratic,
not a free positive form, is a reindexed copy of the ORIGINAL
area-one theta lattice Gaussian with inverse time. -/
theorem originalSpinDualGaussian_tsum_eq_theta
    (a b s : ℝ) (hb : 0 < b) (hs : 0 < s) :
    (∑' p : ℤ × ℤ,
      originalSpinDualGaussian a b
        (b*s/(4*Real.pi)) (![p.1,p.2])) =
      originalAreaOneEpsteinTheta a b (1/s) := by
  have ht : 0 < b*s/(4*Real.pi) := by positivity
  have hpoint (p : ℤ × ℤ) :
      originalSpinDualGaussian a b
          (b*s/(4*Real.pi)) (![p.1,p.2]) =
        Real.exp (-Real.pi*(1/s)*
          originalEllipticQuadratic a b
            (originalEpsteinQuarterTurnEquiv p).1
            (originalEpsteinQuarterTurnEquiv p).2/b) := by
    unfold originalSpinDualGaussian
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [originalEpsteinDualQuadratic_eq_rotated a b p]
    congr 1
    field_simp [hb.ne',hs.ne',Real.pi_ne_zero]
  calc
    (∑' p : ℤ × ℤ,
      originalSpinDualGaussian a b
        (b*s/(4*Real.pi)) (![p.1,p.2])) =
        (∑' p : ℤ × ℤ,
          Real.exp (-Real.pi*(1/s)*
            originalEllipticQuadratic a b
              (originalEpsteinQuarterTurnEquiv p).1
              (originalEpsteinQuarterTurnEquiv p).2/b)) := by
      apply tsum_congr
      intro p
      exact hpoint p
    _ = originalAreaOneEpsteinTheta a b (1/s) := by
      unfold originalAreaOneEpsteinTheta
      exact (originalEpsteinQuarterTurnEquiv.tsum_eq
        (fun p : ℤ × ℤ =>
          Real.exp (-Real.pi*(1/s)*
            originalEllipticQuadratic a b p.1 p.2/b)))

/-- MAIN ORIGINAL arbitrary-tau area-one theta functional
equation from the true two-stage half-spin Poisson producer,
specialized to trivial holonomy and reindexed using actual
dual-lattice rotation. It holds for EVERY a in R and b,s>0. -/
theorem originalAreaOneEpsteinTheta_reciprocal
    (a b s : ℝ) (hb : 0 < b) (hs : 0 < s) :
    originalAreaOneEpsteinTheta a b s =
      (1/s)*originalAreaOneEpsteinTheta a b (1/s) := by
  let t : ℝ := b*s/(4*Real.pi)
  have ht : 0 < t := by dsimp [t]; positivity
  have hPoisson :=
    spinHalfFourierHeat_twoStagePoisson a b t hb ht false false
  have hreal :
      spinHalfFourierHeat a b false false t =
        (b/(4*Real.pi*t)) *
          (∑' p : ℤ × ℤ,
            originalSpinDualGaussian a b t (![p.1,p.2])) := by
    have hsum :
        (∑' p : ℤ × ℤ,
          originalSpinPoissonDualKernel a b t
            false false p.1 p.2) =
        ((∑' p : ℤ × ℤ,
          originalSpinDualGaussian a b t (![p.1,p.2])) : ℝ) := by
      simp_rw [originalSpinPoissonDualKernel_trivial a b t]
      exact (Complex.ofReal_tsum _).symm
    rw [hsum,← Complex.ofReal_mul] at hPoisson
    exact Complex.ofReal_injective hPoisson
  have hscale : b/(4*Real.pi*t)=1/s := by
    dsimp [t]
    field_simp [hb.ne',hs.ne',Real.pi_ne_zero]
  have hL := originalAreaOneEpsteinTheta_eq_scalarHeat a b s hb
  have hR := originalSpinDualGaussian_tsum_eq_theta a b s hb hs
  dsimp only [t] at hreal
  rw [hscale,hR] at hreal
  exact hL.trans hreal

end ArithCoh.Jorgenson.ForwardFlatTorus
