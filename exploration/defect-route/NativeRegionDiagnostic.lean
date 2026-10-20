import DefectAlgebra

/-!
# Conditional diagnostic for the native region

The expected native-region volume identity is an explicit hypothesis below. This
file does not prove that identity for the concrete theta region: valuation
preservation, Haar determinants, and the exact hull calculation still need to be
formalized. The results are therefore conditional algebraic diagnostics, not a
formal counterexample to the current Corollary 3.12 variant.

With that identity, a relaxed pilot comparison needs a defect growing with
`ℓ * Q`. A quadratic defect bound consequently caps `Q` by an explicit expression
whose defect contribution grows linearly in `ℓ`.
-/

namespace Iut.DefectRoute

/-- Conditional on the expected native-volume identity, every relaxed comparison
requires at least the displayed defect. No sign condition on `Q` or `Δ` is needed.
The region identity is not proved or asserted as a fact about the concrete region. -/
lemma native_region_defect_lower_bound {ℓ Q R Δ : ℝ} (hℓ : 7 ≤ ℓ)
    (hregion : R = (ℓ + 5) / 4 * Real.log Real.pi - (ℓ + 1) / 24 * Q)
    (hcomparison : -(Q / (2 * ℓ)) ≤ R + Δ) :
    (ℓ ^ 2 + ℓ - 12) / (24 * ℓ) * Q - (ℓ + 5) / 4 * Real.log Real.pi ≤ Δ := by
  have hℓpos : 0 < ℓ := by linarith
  have hupper : R ≤ ((ℓ + 5) * Real.log Real.pi) / 4 - (ℓ + 1) * Q / 24 := by
    apply le_of_eq
    rw [hregion]
    ring
  have hc := comparison_cleared hℓ hcomparison hupper
  rw [div_mul_eq_mul_div, sub_le_iff_le_add]
  apply (div_le_iff₀ (show 0 < 24 * ℓ by positivity)).2
  nlinarith [hc]

/-- A quadratic defect on the unchanged native region forces this explicit cap on
`Q`. Uniformity of `C` is a separate mathematical requirement. -/
lemma native_region_quadratic_cap {ℓ Q R Δ C : ℝ} (hℓ : 7 ≤ ℓ)
    (hregion : R = (ℓ + 5) / 4 * Real.log Real.pi - (ℓ + 1) / 24 * Q)
    (hcomparison : -(Q / (2 * ℓ)) ≤ R + Δ)
    (hbound : Δ ≤ C * ℓ ^ 2) :
    Q ≤ 6 * ℓ * (ℓ + 5) * Real.log Real.pi / (ℓ ^ 2 + ℓ - 12) +
      24 * ℓ * (C * ℓ ^ 2) / (ℓ ^ 2 + ℓ - 12) := by
  have hℓpos : 0 < ℓ := by linarith
  have hupper : R ≤ ((ℓ + 5) * Real.log Real.pi) / 4 - (ℓ + 1) * Q / 24 := by
    apply le_of_eq
    rw [hregion]
    ring
  have hc := comparison_cleared hℓ hcomparison hupper
  have hb := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 24 * ℓ by positivity)
  rw [← add_div]
  apply (le_div_iff₀ (degree_pos hℓ)).2
  nlinarith [hc, hb]

/-- A simpler cap shows the linear dependence on `ℓ` directly. The assumptions
still include the unformalized native-volume identity and the defect bound. -/
lemma native_region_linear_cap {ℓ Q R Δ C : ℝ} (hℓ : 7 ≤ ℓ)
    (hregion : R = (ℓ + 5) / 4 * Real.log Real.pi - (ℓ + 1) / 24 * Q)
    (hcomparison : -(Q / (2 * ℓ)) ≤ R + Δ)
    (hΔ : 0 ≤ Δ) (hbound : Δ ≤ C * ℓ ^ 2) :
    Q ≤ 12 * Real.log Real.pi + 30 * C * ℓ := by
  have hℓpos : 0 < ℓ := by linarith
  have hupper : R ≤ ((ℓ + 5) * Real.log Real.pi) / 4 - (ℓ + 1) * Q / 24 := by
    apply le_of_eq
    rw [hregion]
    ring
  have hc := comparison_height_bound hℓ hcomparison hupper
  have hd := quadratic_defect_allowance hℓ hΔ hbound
  have hconstant : ℓ * ((ℓ + 5) * Real.log Real.pi) / (ℓ ^ 2 + ℓ - 12) ≤
      2 * Real.log Real.pi := by
    apply (div_le_iff₀ (degree_pos hℓ)).2
    have hp : 0 ≤ ℓ ^ 2 - 3 * ℓ - 24 := by nlinarith
    nlinarith [mul_nonneg (Iut.log_pi_nonneg) hp]
  linarith [hc, hd, hconstant]

end Iut.DefectRoute
