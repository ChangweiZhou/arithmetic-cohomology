import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Faltings 1984 §3, Theorem 2: from smoothing estimates to volume upper bound

This is a conditional source-shaped *two-scale* endpoint for Faltings'
**Theorem 2** (the volume estimate):

  For ε > 0 there exists d(ε) such that for any line bundle L of
  degree d > d(ε):
    Vol({f ∈ H^0(X, L) : ‖f‖ < 1}) ≤ exp(-ε d²).

The preceding theta/Green analysis must produce two functions:
  E(n): normalized smoothing energy, with E(n) large (≥ 2ε eventually);
  C(n): finite linear-in-degree smoothing cost.

For every smoothing parameter n and every positive degree d, the
candidate canonical Haar unit-ball volume V(d) has the quantitative
bound

  -log V(d) ≥ E(n) d^2 - C(n) d.

Theorem 2 follows by CHOOSING n first so E(n) ≥ 2ε,
then d sufficiently large to absorb C(n)d. The proof does not assume
Theorem 2's eventual epsilon bound, nor any arithmetic RR identity.
The analytic energy/cost producer and identification of V with
Faltings's true determinant volume are conditional predecessor gates.

Note on direction: the smoothing estimate gives a LOWER bound on
`-log V(d)` (equivalently, an UPPER bound on `log V(d)`), which is
what yields the required UPPER bound `V(d) ≤ exp(-εd²)` on the volume.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

/-- Theorem 2, conditional on the two-scale theta/Green smoothing
estimate. It is a quantitative epsilon--N deduction rather than an
assumed `o(d^2)` conclusion. The logarithm uses the ACTUAL positive
Haar volume to be supplied by the preceding geometric step.

The smoothing hypothesis provides a LOWER bound on `-log V(d)`
(equivalently, an upper bound on `log V(d)`): for each smoothing
parameter n and degree d ≥ 1,
  E(n) d² - C(n) d ≤ -log V(d),
with E(n) eventually ≥ 2ε. Choosing n first and then d large enough
to absorb the linear cost gives `-log V(d) ≥ εd²`, i.e.
`V(d) ≤ exp(-εd²)`. -/
theorem sectionUnitBallVolume_upper_of_smoothing
    (volume : ℕ → ℝ) (hVolume : ∀ d, 0 < volume d)
    (energy cost : ℕ → ℝ)
    (hEnergyLarge : ∀ η : ℝ, 0 < η → ∃ n : ℕ, η ≤ energy n)
    (hSmoothing : ∀ (n d : ℕ), 1 ≤ d →
      energy n * (d : ℝ)^2 - cost n * (d : ℝ) ≤
        -Real.log (volume d))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      volume d ≤ Real.exp (-(ε * (d : ℝ)^2)) := by
  obtain ⟨n, hn⟩ := hEnergyLarge (2 * ε) (by linarith)
  let c : ℝ := max (cost n) 0
  have hc : 0 ≤ c := le_max_right _ _
  have hcost : cost n ≤ c := le_max_left _ _
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt (c / ε + 1)
  refine ⟨d₀, ?_⟩
  intro d hdge
  have hdgeR : (d₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdge
  have hd : c / ε + 1 < (d : ℝ) := lt_of_lt_of_le hd₀ hdgeR
  have hquot : 0 ≤ c / ε := div_nonneg hc (le_of_lt hε)
  have hdpos : 0 < (d : ℝ) := by linarith
  have hd1 : 1 ≤ d := by
    exact_mod_cast (show (1 : ℝ) ≤ (d : ℝ) by linarith)
  -- Absorb the linear cost: c ≤ ε * d for d large.
  have hcd : c ≤ ε * (d : ℝ) := by
    have hlt : c / ε < (d : ℝ) := by linarith
    have h := (div_lt_iff₀ hε).mp hlt
    linarith [mul_comm (d : ℝ) ε]
  have hcostBound :
      cost n * (d : ℝ) ≤ ε * (d : ℝ)^2 := by
    have h1 : cost n * (d : ℝ) ≤ c * (d : ℝ) :=
      mul_le_mul_of_nonneg_right hcost (le_of_lt hdpos)
    have h2 : c * (d : ℝ) ≤ (ε * (d : ℝ)) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right hcd (le_of_lt hdpos)
    nlinarith [h1, h2]
  have henergyBound :
      (2 * ε) * (d : ℝ)^2 ≤ energy n * (d : ℝ)^2 :=
    mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  have hbound := hSmoothing n d hd1
  -- Combine: -log V(d) ≥ 2εd² - εd² = εd².
  have hlog : Real.log (volume d) ≤ -(ε * (d : ℝ)^2) := by
    have h1 : (2 * ε) * (d : ℝ)^2 - ε * (d : ℝ)^2 ≤
        energy n * (d : ℝ)^2 - cost n * (d : ℝ) := by linarith
    have h2 : (2 * ε) * (d : ℝ)^2 - ε * (d : ℝ)^2 = ε * (d : ℝ)^2 := by ring
    linarith [hbound]
  calc
    volume d = Real.exp (Real.log (volume d)) :=
      (Real.exp_log (hVolume d)).symm
    _ ≤ Real.exp (-(ε * (d : ℝ)^2)) := Real.exp_le_exp.mpr hlog

end ArithCoh.Faltings.Calculus
