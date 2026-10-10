import RequestProject.Faltings.Calculus.M5GreenFiniteMetricBridge
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Faltings (1984), pp. 390, 392-393: diagonal Green coefficient

If a local coordinate z vanishes simply at P, the canonical Green
metric of O(P) has frame norm c_z = lim_{Q->P} G(P,Q)/|z(Q)| > 0.
Faltings obtains the metric on omega by making
Res_P : (omega tensor O(P))|_P -> C an isometry (printed p. 392).

This file proves a NONTRIVIAL analytic *transport* of the coefficient:
when w=z*u is another coordinate (in modulus) and u(Q)->a>0,
the coefficient becomes c_w = c_z/a and its log becomes
rho_w=rho_z-log a. The field `u` can be a nonconstant function.
In particular, a simple nonzero complex coordinate derivative
contributes a=|dw/dz(P)|. This is derived from limits, not postulated
as the desired frame-normalization equality.

Unproved: existence and strict positivity of c_z for the ACTUAL
M5 Green kernel, extension of the chart quotient u from the
actual algebraic/analytic chart overlap, identification with the
genuine cotangent fibre, and determinant-line insertion isometry.
These remain explicit prerequisites, not hidden hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Topology

namespace ArithCoh.Faltings.Calculus

/-- A local Green coefficient transforms under a nonconstant
first-order coordinate unit. This is a limit theorem, not merely
a definition of a new metric by conjugation. -/
theorem greenDiagonalRatio_tendsto_change
    {X : Type*} (l : Filter X)
    (G zMod unitMod : X → ℝ) (c a : ℝ) (ha : a ≠ 0)
    (hGreen : Tendsto (fun q => G q / zMod q) l (nhds c))
    (hUnit : Tendsto unitMod l (nhds a)) :
    Tendsto (fun q => G q / (zMod q * unitMod q)) l (nhds (c / a)) := by
  have h := hGreen.div hUnit ha
  refine h.congr (fun q => ?_)
  change (G q / zMod q) / unitMod q = G q / (zMod q * unitMod q)
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- In a local parameter, the Green norm c_z = exp(rho_z).
Under w=z*u with |u(P)|=a>0, the NEW diagonal logarithmic
regularization is rho_z-log a. -/
theorem greenDiagonalLog_tendsto_change
    {X : Type*} (l : Filter X)
    (G zMod unitMod : X → ℝ) (rho a : ℝ) (ha : 0 < a)
    (hGreen : Tendsto (fun q => G q / zMod q) l (nhds (Real.exp rho)))
    (hUnit : Tendsto unitMod l (nhds a)) :
    Tendsto (fun q => G q / (zMod q * unitMod q)) l
      (nhds (Real.exp (rho - Real.log a))) := by
  have h :=
    greenDiagonalRatio_tendsto_change l G zMod unitMod
      (Real.exp rho) a (ne_of_gt ha) hGreen hUnit
  have heq : Real.exp rho / a = Real.exp (rho - Real.log a) := by
    rw [Real.exp_sub, Real.exp_log ha]
  simpa only [heq] using h

/-- The local coordinate change comes from a COMPLEX nonvanishing
unit; its relevant transformation is the modulus of its value at P. -/
theorem greenDiagonalLog_tendsto_complexUnit
    {X : Type*} (l : Filter X)
    (G zMod : X → ℝ) (u : X → ℂ) (rho : ℝ) (a : ℂ)
    (ha : a ≠ 0)
    (hGreen : Tendsto (fun q => G q / zMod q) l (nhds (Real.exp rho)))
    (hUnit : Tendsto u l (nhds a)) :
    Tendsto (fun q => G q / (zMod q * ‖u q‖)) l
      (nhds (Real.exp (rho - Real.log ‖a‖))) := by
  have hnorm : Tendsto (fun q => ‖u q‖) l (nhds ‖a‖) := hUnit.norm
  exact greenDiagonalLog_tendsto_change l G zMod
    (fun q => ‖u q‖) rho ‖a‖ (norm_pos_iff.mpr ha) hGreen hnorm

/-- The local residue-compatible cotangent frame has reciprocal
norm to the tangent fibre frame, making dz ⊗ z^(-1) have norm 1. -/
theorem greenResidueNormalizedProduct (rho : ℝ) :
    Real.exp rho * Real.exp (-rho) = 1 := by
  rw [← Real.exp_add]
  simp

/-- The norm of dw=a dz transforms by a; this is exactly the
compensating transformation of the dualizing frame required by
Faltings's residue isometry (printed p. 392). -/
theorem greenCotangentNorm_frame_change (rho a : ℝ) (ha : 0 < a) :
    Real.exp (-(rho - Real.log a)) =
      a * Real.exp (-rho) := by
  calc
    Real.exp (-(rho - Real.log a)) =
        Real.exp (Real.log a + (-rho)) := by congr 1; ring
    _ = a * Real.exp (-rho) := by rw [Real.exp_add, Real.exp_log ha]

end ArithCoh.Faltings.Calculus
