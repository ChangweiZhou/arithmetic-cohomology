module

public import RequestProject.Archimedean.M5NormDefectCore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Exact declaration-body extraction from RequestProject/DRR/ArithmeticDRRIsometry_Lemma2.lean.
The old module retains all prior public imports and re-exports this core.
No declaration name, statement or proof body is changed. -/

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
  /- The Quillen/L² defect is fibre-dependent: it is NOT the universal
      Deligne constant a(g). The missing geometric comparison is separately
      named in `DeligneUniversalComparison`, rather than assumed here. -/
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

/-- The genuinely missing *Deligne isometry up to the universal constant*,
where a(g) concerns the composite Quillen-to-Arakelov metric comparison.
Unlike the former `anomaly_ag` field, this condition does not equate
the fibre-dependent analytic torsion with a genus-only number. This Prop
is a proof OBLIGATION, not an input packaged in `MetrizedDRRInput`. -/
def DeligneUniversalComparison {g : ℕ} (I : MetrizedDRRInput g) : Prop :=
  m5NormDefect I.lamQuillen I.rhsArakelov I.mu = I.NC.a_g

end ArithCoh.DRR.Isometry
