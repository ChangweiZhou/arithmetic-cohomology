import RequestProject.Parshin.IterationThirtySix.NetWitness
import Mathlib.Tactic

/-! Proved discriminant logarithmic growth and explicit conditional arithmetic
error bounds. Stable Hodge and boundary comparisons are hypotheses, not producers. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationForty

def pencilDelta (t : ℝ) : ℝ := 256 * t ^ 3 - 27

theorem discriminant_log_bounds {t : ℝ} (ht : 1 ≤ t) :
    Real.log 229 ≤ Real.log (pencilDelta t) - 3 * Real.log t ∧
    Real.log (pencilDelta t) - 3 * Real.log t ≤ Real.log 256 := by
  have hp : 0 < t := by linarith
  have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ ht
  have hd : 0 < pencilDelta t := by unfold pencilDelta; nlinarith
  have hlo : 229 * t ^ 3 ≤ pencilDelta t := by unfold pencilDelta; nlinarith
  have hup : pencilDelta t ≤ 256 * t ^ 3 := by unfold pencilDelta; linarith
  have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 229 * t ^ 3) hlo
  have h2 := Real.log_le_log hd hup
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1 h2
  norm_num only [Nat.cast_ofNat] at h1 h2
  constructor <;> linarith

theorem discriminant_log_abs_bound {t : ℝ} (ht : 1 ≤ t) :
    |Real.log (pencilDelta t) - 3 * Real.log t| ≤ Real.log 256 := by
  have h := discriminant_log_bounds ht
  have hz : 0 ≤ Real.log 229 := Real.log_nonneg (by norm_num)
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.log (pencilDelta t) - 3 * Real.log t)]
  exact h.2

/-- Separating-only saturation from the actual divisor relations, supplied
as explicit geometric identities. Smooth-locus avoidance alone does not provide them. -/
theorem separating_saturation {lambda delta₀ delta₁ H kappa : ℝ}
    (hH : H = 9 * lambda - delta₀ - 3 * delta₁)
    (hk : kappa = 12 * lambda - delta₀ - delta₁)
    (hAvoid : H = 0) (hSeparate : delta₀ = 0) : kappa = 3 * delta₁ := by
  have h := ArithCoh.Parshin.IterationThirtySix.horikawa_defect hH hk
  rw [hAvoid, hSeparate] at h
  linarith

/-- The exact error budget, retaining the arithmetic Noether normalization. -/
theorem picard_defect_identity {t h W D delta eh eD c : ℝ}
    (hN : 12 * h = W + D + delta + c)
    (hH : h = (2 / 3) * Real.log t - (1 / 6) * Real.log (pencilDelta t) + eh)
    (hD : D = (1 / 6) * Real.log (pencilDelta t) + eD) :
    W - 3 * (D + delta) =
      -(8 / 3) * (Real.log (pencilDelta t) - 3 * Real.log t) +
        12 * eh - 4 * eD - 4 * delta - c := by
  rw [hH, hD] at hN
  linarith

/-- XL.1's numerical diagnostic has no hidden logarithmic term once the
stable-height comparison error is bounded. That error bound remains an input. -/
theorem height_diagnostic_bound {t h eh CH : ℝ} (ht : 1 ≤ t)
    (hH : h = (2 / 3) * Real.log t - (1 / 6) * Real.log (pencilDelta t) + eh)
    (hh : |eh| ≤ CH) :
    |12 * h - (2 / 3) * Real.log (pencilDelta t)| ≤
      (8 / 3) * Real.log 256 + 12 * CH := by
  have hr := discriminant_log_abs_bound ht
  have heq : 12 * h - (2 / 3) * Real.log (pencilDelta t) =
      -(8 / 3) * (Real.log (pencilDelta t) - 3 * Real.log t) + 12 * eh := by
    rw [hH]; ring
  rw [heq]
  have ha := abs_add_le (-(8 / 3) * (Real.log (pencilDelta t) - 3 * Real.log t)) (12 * eh)
  simp only [abs_mul] at ha
  norm_num at ha
  simp only [neg_mul]
  linarith

/-- Explicit two-sided saturation bound, conditional on the same-model
stable height, boundary, delta and Noether comparisons. -/
theorem picard_defect_bound {t h W D delta eh eD c CH CD Cdelta : ℝ}
    (ht : 1 ≤ t) (hN : 12 * h = W + D + delta + c)
    (hH : h = (2 / 3) * Real.log t - (1 / 6) * Real.log (pencilDelta t) + eh)
    (hD : D = (1 / 6) * Real.log (pencilDelta t) + eD)
    (hh : |eh| ≤ CH) (hd : |eD| ≤ CD) (hdelta : |delta| ≤ Cdelta) :
    |W - 3 * (D + delta)| ≤
      (8 / 3) * Real.log 256 + 12 * CH + 4 * CD + 4 * Cdelta + |c| := by
  rw [picard_defect_identity hN hH hD]
  have hr := discriminant_log_abs_bound ht
  have h1 := abs_add_le (-(8 / 3) * (Real.log (pencilDelta t) - 3 * Real.log t)) (12 * eh)
  have h2 := abs_sub_le (-(8 / 3) * (Real.log (pencilDelta t) - 3 * Real.log t) + 12 * eh) 0 (4 * eD)
  have h3 := abs_sub_le (-(8 / 3) * (Real.log (pencilDelta t) - 3 * Real.log t) + 12 * eh - 4 * eD) 0 (4 * delta)
  have h4 := abs_sub_le (-(8 / 3) * (Real.log (pencilDelta t) - 3 * Real.log t) + 12 * eh - 4 * eD - 4 * delta) 0 c
  simp only [sub_zero,zero_sub,abs_neg,abs_mul] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  simp only [neg_mul]
  linarith

/-- The Kodaira ratio is a deduction from actual surface identities and strict
BMY; no fibration or uniformization is constructed by this arithmetic lemma. -/
theorem kodaira_ratio {g kappa Ksq c₂ : ℝ} (hg : 1 < g)
    (hc₂ : c₂ = 8 * (g - 1)) (hK : Ksq = kappa + 16 * (g - 1))
    (hStrict : Ksq < 3 * c₂) :
    kappa / (8 * (g - 1)) = Ksq / c₂ - 2 ∧ kappa / (8 * (g - 1)) < 1 := by
  have hd : 0 < 8 * (g - 1) := by linarith
  have hg0 : g-1≠0 := ne_of_gt (by linarith : 0<g-1)
  constructor
  · rw [hc₂, hK]; field_simp [hg0]; ring
  · apply (div_lt_one hd).mpr
    rw [hc₂, hK] at hStrict
    linarith

end ArithCoh.Parshin.IterationForty
