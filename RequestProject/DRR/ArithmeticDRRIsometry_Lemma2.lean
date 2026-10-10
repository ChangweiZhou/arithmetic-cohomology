module

public import RequestProject.Archimedean.M5DeltaDefect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# DRR isometry — Lemma 2: normalization constants and metrized input

The pinned normalization constants (papers' exact statements) and the
metrized input structure bundling the full setup. Every field whose proof
belongs to a feeder stream is a named hypothesis.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open ArithCoh.Archimedean

namespace ArithCoh.DRR.Isometry

/-- The pinned normalization constants.
    * `a_g`, `a0`, `ag_factor`: Deligne's constant and Jorgenson's evaluation
      a(g) = (1−g)·a(0) (DelConstant_JJ_30May2019.pdf).
    * `c_g`: Wentworth's bosonization constant (Wentworth 2008, Thm 1.3).
    * `shift_2pi`: the 4·log(2π) shift by which raw a₀ differs across
      normalizations (route-decision analysis). -/
structure NormalizationConstants (g : ℕ) where
  a_g : ℝ
  a0 : ℝ
  ag_factor : a_g = (1 - (g : ℝ)) * a0
  c_g : ℝ
  shift_2pi : ℝ
  shift_2pi_eq : shift_2pi = 4 * Real.log (2 * Real.pi)

/-- The full metrized input for the arithmetic DRR isometry. -/
structure MetrizedDRRInput (g : ℕ) where
  NC : NormalizationConstants g
  /-- λ(L)^12 with the Quillen metric (HEAT-ZETA). -/
  lamQuillen : M5MetrizedLine
  /-- λ(L)^12 with the L² metric. -/
  lamL2 : M5MetrizedLine
  /-- The Quillen anomaly (HEAT-ZETA): defect of id : Quillen → L². -/
  anomaly : ℝ
  anomaly_eq : m5NormDefect lamQuillen lamL2 1 = anomaly
  /-- The anomaly is Deligne's a(g) (Jorgenson 2019; DELIGNE-CONSTANT). -/
  anomaly_ag : anomaly = NC.a_g
  /-- The right-hand side with the Arakelov metric. -/
  rhsArakelov : M5MetrizedLine
  /-- The right-hand side with the Faltings metric. -/
  rhsFaltings : M5MetrizedLine
  /-- The Faltings correction (WENTWORTH): defect of id : Arakelov → Faltings. -/
  faltingsCorrection : ℝ
  faltingsCorrection_eq : m5NormDefect rhsArakelov rhsFaltings 1 = faltingsCorrection
  /-- The correction is Wentworth's c_g up to the pinned 4·log(2π) shift. -/
  faltingsCorrection_cg : faltingsCorrection = NC.c_g + NC.shift_2pi
  /-- The scalar of the DRR isomorphism μ : λ^12 → RHS
      (the Pic-level isomorphism from §5, realized on generators). -/
  mu : ℂ
  mu_ne : mu ≠ 0

end ArithCoh.DRR.Isometry
