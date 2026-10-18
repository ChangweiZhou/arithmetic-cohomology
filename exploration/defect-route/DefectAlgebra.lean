import Iut.Implication.Theorem110

/-!
# Algebra for a comparison with an explicit defect

This exploratory file proves only numerical consequences. The comparison
`-Q / (2 * ℓ) ≤ R + Δ` is a hypothesis, not a theorem about the IUT regions.
No existing theorem or definition is changed.
-/

namespace Iut.DefectRoute

/-- The coefficient obtained after combining the two pilot-volume bounds is positive. -/
lemma degree_pos {ℓ : ℝ} (hℓ : 7 ≤ ℓ) : 0 < ℓ ^ 2 + ℓ - 12 := by
  nlinarith

/-- A comparison with defect and the averaged local upper bound, with denominators
cleared. No sign condition on `Q`, `R`, `B`, or `Δ` is needed for this algebra. -/
lemma comparison_cleared {ℓ Q R B Δ : ℝ} (hℓ : 7 ≤ ℓ)
    (hcomparison : -(Q / (2 * ℓ)) ≤ R + Δ)
    (hupper : R ≤ B / 4 - (ℓ + 1) * Q / 24) :
    (ℓ ^ 2 + ℓ - 12) * Q ≤ 6 * ℓ * B + 24 * ℓ * Δ := by
  have hℓpos : 0 < ℓ := by linarith
  rw [← neg_div] at hcomparison
  have hc := (div_le_iff₀ (show 0 < 2 * ℓ by positivity)).mp hcomparison
  have hu := mul_le_mul_of_nonneg_left hupper (show 0 ≤ 24 * ℓ by positivity)
  nlinarith [hc, hu]

/-- The comparison's defect contributes exactly `4ℓΔ/(ℓ²+ℓ−12)` to a bound on `Q/6`. -/
lemma comparison_height_bound {ℓ Q R B Δ : ℝ} (hℓ : 7 ≤ ℓ)
    (hcomparison : -(Q / (2 * ℓ)) ≤ R + Δ)
    (hupper : R ≤ B / 4 - (ℓ + 1) * Q / 24) :
    Q / 6 ≤ ℓ * B / (ℓ ^ 2 + ℓ - 12) +
      4 * ℓ * Δ / (ℓ ^ 2 + ℓ - 12) := by
  rw [← add_div]
  apply (le_div_iff₀ (degree_pos hℓ)).2
  have hc := comparison_cleared hℓ hcomparison hupper
  nlinarith [hc]

/-- A convenient bound uniform over `ℓ ≥ 7`. -/
lemma defect_le_five_div {ℓ Δ : ℝ} (hℓ : 7 ≤ ℓ) (hΔ : 0 ≤ Δ) :
    4 * ℓ * Δ / (ℓ ^ 2 + ℓ - 12) ≤ 5 * Δ / ℓ := by
  have hℓpos : 0 < ℓ := by linarith
  apply (div_le_div_iff₀ (degree_pos hℓ) hℓpos).2
  have hp : 0 ≤ ℓ ^ 2 + 5 * ℓ - 60 := by nlinarith
  nlinarith [mul_nonneg hΔ hp]

/-- In particular, a uniform quadratic defect costs at most a linear term. The
uniformity of `C` over arithmetic inputs is an additional mathematical requirement. -/
lemma quadratic_defect_allowance {ℓ Δ C : ℝ} (hℓ : 7 ≤ ℓ) (hΔ : 0 ≤ Δ)
    (hbound : Δ ≤ C * ℓ ^ 2) :
    4 * ℓ * Δ / (ℓ ^ 2 + ℓ - 12) ≤ 5 * C * ℓ := by
  have hℓpos : 0 < ℓ := by linarith
  calc
    4 * ℓ * Δ / (ℓ ^ 2 + ℓ - 12) ≤ 5 * Δ / ℓ := defect_le_five_div hℓ hΔ
    _ ≤ 5 * (C * ℓ ^ 2) / ℓ := by
      exact div_le_div_of_nonneg_right (by linarith) hℓpos.le
    _ = 5 * C * ℓ := by field_simp

/-- A relative defect bounded by `εℓQ` costs at most `5εQ` in the height inequality.
Existence of such a bound is not proved here. -/
lemma relative_defect_allowance {ℓ Δ ε Q : ℝ} (hℓ : 7 ≤ ℓ) (hΔ : 0 ≤ Δ)
    (hbound : Δ ≤ ε * ℓ * Q) :
    4 * ℓ * Δ / (ℓ ^ 2 + ℓ - 12) ≤ 5 * ε * Q := by
  have hℓpos : 0 < ℓ := by linarith
  calc
    4 * ℓ * Δ / (ℓ ^ 2 + ℓ - 12) ≤ 5 * Δ / ℓ := defect_le_five_div hℓ hΔ
    _ ≤ 5 * (ε * ℓ * Q) / ℓ := by
      exact div_le_div_of_nonneg_right (by linarith) hℓpos.le
    _ = 5 * ε * Q := by field_simp

/-- The original numerical assembly, allowing the explicitly displayed defect.
This is a consequence of `Iut.assembly`, not a replacement for it. -/
lemma assembly_with_error {ℓ d D Q S T P DF E e lg Δ : ℝ}
    (hℓ : 7 ≤ ℓ) (hd : 1 ≤ d) (hD : 0 ≤ D)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hP0 : 0 ≤ P) (hP : P ≤ 2) (hDF : 0 ≤ DF)
    (hlg0 : 0 ≤ lg) (hlg : lg ≤ ℓ) (he : 552960 * ℓ ≤ e) (hE : e ≤ E)
    (h1 : -12 * Q ≤ 6 * ℓ * (ℓ + 5) * D - ℓ * (ℓ + 1) * Q + 24 * ℓ * S +
      24 * ℓ * (ℓ + 5) * T + 6 * ℓ * (ℓ + 5) * P + 24 * ℓ * Δ)
    (h2 : D ≤ DF + 2 * lg + 21) (h3 : S ≤ 2 * d * DF + 5 + lg)
    (h4 : 2 * T ≤ 3 * E) :
    ℓ * Q ≤ 6 * (ℓ + 20 * d) * DF + 120 * ℓ * E +
      24 * ℓ ^ 2 * Δ / (ℓ ^ 2 + ℓ - 12) := by
  have hℓpos : 0 < ℓ := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hcoef := degree_pos hℓ
  set δ : ℝ := 24 * ℓ * Δ / (ℓ ^ 2 + ℓ - 12) with hδ
  have hδeq : (ℓ ^ 2 + ℓ - 12) * δ = 24 * ℓ * Δ := by
    rw [hδ]
    exact mul_div_cancel₀ _ (ne_of_gt hcoef)
  have hδmul : ℓ * δ = 24 * ℓ ^ 2 * Δ / (ℓ ^ 2 + ℓ - 12) := by
    rw [hδ]
    ring
  have hbase : 0 ≤ 6 * (ℓ + 20 * d) * DF + 120 * ℓ * E := by
    have hd0 : 0 ≤ d := by linarith
    positivity
  suffices ℓ * Q ≤ 6 * (ℓ + 20 * d) * DF + 120 * ℓ * E + ℓ * δ by
    rwa [hδmul] at this
  by_cases hQ' : 0 ≤ Q - δ
  · have h1' : -12 * (Q - δ) ≤ 6 * ℓ * (ℓ + 5) * D -
        ℓ * (ℓ + 1) * (Q - δ) + 24 * ℓ * S +
        24 * ℓ * (ℓ + 5) * T + 6 * ℓ * (ℓ + 5) * P := by
      nlinarith [h1, hδeq]
    have key := Iut.assembly hℓ hd hD hQ' hS hT hP0 hP hDF hlg0 hlg he hE h1'
      h2 h3 h4
    nlinarith [key]
  · have hQδ : Q ≤ δ := by linarith
    have hm := mul_le_mul_of_nonneg_left hQδ hℓpos.le
    linarith [hm]

/-- Dividing the assembly by `6ℓ` gives precisely the advertised additional height
allowance. This theorem assumes the cleared comparison as `h1`. -/
lemma assembly_height_with_error {ℓ d D Q S T P DF E e lg Δ : ℝ}
    (hℓ : 7 ≤ ℓ) (hd : 1 ≤ d) (hD : 0 ≤ D)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hP0 : 0 ≤ P) (hP : P ≤ 2) (hDF : 0 ≤ DF)
    (hlg0 : 0 ≤ lg) (hlg : lg ≤ ℓ) (he : 552960 * ℓ ≤ e) (hE : e ≤ E)
    (h1 : -12 * Q ≤ 6 * ℓ * (ℓ + 5) * D - ℓ * (ℓ + 1) * Q + 24 * ℓ * S +
      24 * ℓ * (ℓ + 5) * T + 6 * ℓ * (ℓ + 5) * P + 24 * ℓ * Δ)
    (h2 : D ≤ DF + 2 * lg + 21) (h3 : S ≤ 2 * d * DF + 5 + lg)
    (h4 : 2 * T ≤ 3 * E) :
    Q / 6 ≤ (1 + 20 * d / ℓ) * DF + 20 * E +
      4 * ℓ * Δ / (ℓ ^ 2 + ℓ - 12) := by
  have hℓpos : 0 < ℓ := by linarith
  have key := assembly_with_error hℓ hd hD hS hT hP0 hP hDF hlg0 hlg he hE h1 h2 h3 h4
  have hform : (1 + 20 * d / ℓ) * DF + 20 * E +
      4 * ℓ * Δ / (ℓ ^ 2 + ℓ - 12) =
      (6 * (ℓ + 20 * d) * DF + 120 * ℓ * E +
        24 * ℓ ^ 2 * Δ / (ℓ ^ 2 + ℓ - 12)) / (6 * ℓ) := by
    field_simp
    ring
  rw [hform]
  apply (le_div_iff₀ (show 0 < 6 * ℓ by positivity)).2
  nlinarith [key]

end Iut.DefectRoute
