module

public import RequestProject.Faltings.Calculus.DetCohomologyDefs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.Linarith

/-!
# Formal track — Theorem 2: the volume bound

For `ε > 0` there is `d(ε)` such that every line bundle `ℒ` of degree
`d > d(ε)` satisfies `Vol({f : ‖f‖ < 1}) ≤ exp(−εd²)` (volume w.r.t. the
Theorem-1 metric on `χ(RΓ) = Γ`, since `H¹ = 0` in high degree).
The existence of `d(ε)` (Minkowski + theta geometry) is the named input;
monotonicity in `ε` and eventual smallness are proved.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

variable {X : ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable (S : ArakelovSetup X Div)
variable {dd : DetData Div} (sys : DetSystem S dd)

/-- Theorem 2: the volume bound with its constant `d(ε)`. Named. -/
public structure FaltingsTheorem2 where
  ballVol : MetrizedBundle Div → ℝ
  ballVol_pos : ∀ B, 0 < ballVol B
  volBound : ∀ ε : ℝ, 0 < ε → ℝ
  volBound_spec : ∀ (ε : ℝ) (hε : 0 < ε) (B : MetrizedBundle Div),
    S.deg B.cls > volBound ε hε →
    ballVol B ≤ Real.exp (-ε * (S.deg B.cls) ^ 2)

variable (t2 : FaltingsTheorem2 S)

/-- The bound is monotone in `ε`: a constant for `ε₂` works for `ε₁ ≤ ε₂`. -/
public theorem volume_bound_mono {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h12 : ε₁ ≤ ε₂)
    (B : MetrizedBundle Div)
    (hd : S.deg B.cls > t2.volBound ε₂ (lt_of_lt_of_le h1 h12)) :
    t2.ballVol B ≤ Real.exp (-ε₁ * (S.deg B.cls) ^ 2) := by
  have hle := t2.volBound_spec ε₂ (lt_of_lt_of_le h1 h12) B hd
  have hexp : Real.exp (-ε₂ * (S.deg B.cls) ^ 2)
      ≤ Real.exp (-ε₁ * (S.deg B.cls) ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (S.deg B.cls), h12]
  linarith

/-- Unit balls have volume `< 1` in large degree (what the proof uses). -/
public theorem volume_eventually_lt_one {ε : ℝ} (hε : 0 < ε)
    (B : MetrizedBundle Div)
    (hd : S.deg B.cls > t2.volBound ε hε) (hdpos : 0 < S.deg B.cls) :
    t2.ballVol B < 1 := by
  have hle := t2.volBound_spec ε hε B hd
  have hexp : Real.exp (-ε * (S.deg B.cls) ^ 2) < 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp_of_lt
    have hd2 : (0:ℝ) < (S.deg B.cls)^2 := pow_pos hdpos 2
    have hpos : (0:ℝ) < ε * (S.deg B.cls)^2 := mul_pos hε hd2
    linarith
  linarith

end ArithCoh.Faltings.Calculus.Formal
