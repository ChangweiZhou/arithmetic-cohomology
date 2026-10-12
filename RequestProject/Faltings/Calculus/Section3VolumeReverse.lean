import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Faltings 1984 §3, Theorem 2: reverse from smoothing estimates to volume

This is a conditional source-shaped *two-scale* endpoint, not a
restatement of the final lower bound. The preceding theta/Green
analysis must produce two functions:
  E(n): normalized smoothing energy, with inf_n E(n) <= 0;
  C(n): finite linear-in-degree smoothing cost.

For every smoothing parameter n and every positive degree d, the
candidate canonical Haar unit-ball volume V(d) has the quantitative
bound

  -log V(d) <= E(n) d^2 + C(n) d.

Theorem 2 follows by CHOOSING n first so E(n) <= epsilon/2,
then d sufficiently large to absorb C(n)d. The proof does not assume
Theorem 2's eventual epsilon bound, nor any arithmetic RR identity.
The analytic energy/cost producer and identification of V with
Faltings's true determinant volume are conditional predecessor gates.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

/-- Theorem 2, conditional on the two-scale theta/Green smoothing
estimate. It is a quantitative epsilon--N deduction rather than an
assumed `o(d^2)` conclusion. The logarithm uses the ACTUAL positive
Haar volume to be supplied by the preceding geometric step. -/
theorem sectionUnitBallVolume_lower_of_smoothing
    (volume : ℕ → ℝ) (hVolume : ∀ d, 0 < volume d)
    (energy cost : ℕ → ℝ)
    (hEnergySmall : ∀ η : ℝ, 0 < η → ∃ n : ℕ, energy n ≤ η)
    (hSmoothing : ∀ (n d : ℕ), 1 ≤ d →
      -Real.log (volume d) ≤
        energy n * (d : ℝ)^2 + cost n * (d : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      Real.exp (-(ε * (d : ℝ)^2)) ≤ volume d := by
  obtain ⟨n, hn⟩ := hEnergySmall (ε / 2) (by linarith)
  let c : ℝ := max (cost n) 0
  have hc : 0 ≤ c := le_max_right _ _
  have hcost : cost n ≤ c := le_max_left _ _
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt (2 * c / ε + 1)
  refine ⟨d₀, ?_⟩
  intro d hdge
  have hdgeR : (d₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdge
  have hd : 2 * c / ε + 1 < (d : ℝ) := lt_of_lt_of_le hd₀ hdgeR
  have hquot : 0 ≤ 2 * c / ε := div_nonneg (by positivity) (le_of_lt hε)
  have hdpos : 0 < (d : ℝ) := by linarith
  have hd1 : 1 ≤ d := by
    exact_mod_cast (show (1 : ℝ) ≤ (d : ℝ) by linarith)
  have hdom : 2 * c ≤ ε * (d : ℝ) := by
    have hlt : 2 * c / ε < (d : ℝ) := by linarith
    simpa [mul_comm] using le_of_lt ((div_lt_iff₀ hε).mp hlt)
  have hcostBound :
      cost n * (d : ℝ) ≤ (ε / 2) * (d : ℝ)^2 := by
    have h1 := mul_le_mul_of_nonneg_right hcost (le_of_lt hdpos)
    have h2 := mul_le_mul_of_nonneg_right hdom (le_of_lt hdpos)
    nlinarith
  have henergyBound :
      energy n * (d : ℝ)^2 ≤ (ε / 2) * (d : ℝ)^2 :=
    mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  have hbound := hSmoothing n d hd1
  have hlog : -(ε * (d : ℝ)^2) ≤ Real.log (volume d) := by
    linarith
  calc
    Real.exp (-(ε * (d : ℝ)^2)) ≤ Real.exp (Real.log (volume d)) :=
      Real.exp_le_exp.mpr hlog
    _ = volume d := Real.exp_log (hVolume d)

end ArithCoh.Faltings.Calculus
