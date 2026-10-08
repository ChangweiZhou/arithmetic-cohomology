module
public import RequestProject.Parshin.FermatVojta.Descent

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.FermatTameNormalization

/-! Numerical consumers of a canonical point-height inequality. The inequality
is an explicit, unproved input for moving bounded-degree points, not a consequence
of Roth, a curve-discriminant estimate, or the local integral-closure computation.
All constants, including excluded-place and canonical-height errors, survive. -/

def CanonicalFieldVojtaInput (canonicalHeight fieldDisc beta height constant : ℝ) : Prop :=
  canonicalHeight ≤ fieldDisc + beta * height + constant

def sharpCoefficient (n : ℕ) (beta : ℝ) : ℝ :=
  ((n : ℝ) - 3 - (n : ℝ) * beta) / ((n : ℝ) - 1)

theorem sharpCoefficient_positive {n : ℕ} (hn : 3 < n) {beta : ℝ}
    (hb : beta < ((n : ℝ) - 3) / n) : 0 < sharpCoefficient n beta := by
  have hnR : (3 : ℝ) < n := by exact_mod_cast hn
  have hnum : 0 < (n : ℝ) - 3 - (n : ℝ) * beta := by
    have h := (lt_div_iff₀ (by linarith : (0 : ℝ) < n)).mp hb
    nlinarith
  exact div_pos hnum (by linarith)

/-- The sharper coefficient follows from the improved field-discriminant cost,
with no suppression of the signed height error or excluded-place correction. -/
theorem canonical_field_descent {n : ℕ} (hn : 1 < n)
    {H canonicalHeight fieldDisc truncatedCount beta heightError
      discConstant vojtaConstant : ℝ}
    (hheight : (((n : ℝ) - 3) / n) * H - heightError ≤ canonicalHeight)
    (hdisc : fieldDisc ≤ (((n : ℝ) - 1) / n) * truncatedCount + discConstant)
    (hvojta : CanonicalFieldVojtaInput canonicalHeight fieldDisc beta H vojtaConstant) :
    sharpCoefficient n beta * H ≤ truncatedCount +
      ((n : ℝ) / ((n : ℝ) - 1)) * (heightError + discConstant + vojtaConstant) := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  let b : ℝ := ((n : ℝ) - 1) / n
  have hb : 0 < b := div_pos (by linarith) (by linarith)
  have hc : b * sharpCoefficient n beta = ((n : ℝ) - 3) / n - beta := by
    dsimp [b, sharpCoefficient]
    field_simp
    <;> ring
  have he : b * ((n : ℝ) / ((n : ℝ) - 1)) = 1 := by
    dsimp [b]
    field_simp
  apply (mul_le_mul_iff_right₀ hb).mp
  unfold CanonicalFieldVojtaInput at hvojta
  have hcombined : (b * sharpCoefficient n beta) * H ≤
      b * truncatedCount + (heightError + discConstant + vojtaConstant) := by
    rw [hc]
    dsimp [b]
    nlinarith
  calc
    _ = (b * sharpCoefficient n beta) * H := by ring
    _ ≤ _ := hcombined
    _ = _ := by
      symm
      calc
        b * (truncatedCount + ((n : ℝ) / ((n : ℝ) - 1)) *
            (heightError + discConstant + vojtaConstant)) =
            b * truncatedCount + (b * ((n : ℝ) / ((n : ℝ) - 1))) *
              (heightError + discConstant + vojtaConstant) := by ring
        _ = _ := by rw [he, one_mul]

theorem sharpCoefficient_comparison {n : ℕ} (hn : 1 < n) (beta : ℝ) :
    sharpCoefficient n beta = ((n : ℝ) / ((n : ℝ) - 1)) *
      (1 - 3 / n - beta) := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold sharpCoefficient
  field_simp
  <;> ring

theorem sharpCoefficient_strict_improvement {n : ℕ} (hn : 3 < n) {beta : ℝ}
    (hb : beta < ((n : ℝ) - 3) / n) :
    1 - 3 / n - beta < sharpCoefficient n beta := by
  have hnR : (3 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hpositive : 0 < 1 - 3 / (n : ℝ) - beta := by
    have h := (lt_div_iff₀ (by linarith : (0 : ℝ) < n)).mp hb
    have hid : ((n : ℝ) - 3) / n = 1 - 3 / n := by field_simp <;> ring
    rw [hid] at hb
    linarith
  rw [sharpCoefficient_comparison (by omega : 1 < n)]
  have hfactor : 1 < (n : ℝ) / ((n : ℝ) - 1) := by
    apply (lt_div_iff₀ (by linarith)).mpr
    linarith
  nlinarith

theorem sharpCoefficient_epsilon {n : ℕ} (hn : 1 < n) (epsilon : ℝ) :
    sharpCoefficient n (epsilon * ((n : ℝ) - 1) / n) =
      ((n : ℝ) - 3) / ((n : ℝ) - 1) - epsilon := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold sharpCoefficient
  field_simp
  <;> ring

theorem quartic_sharpCoefficient : sharpCoefficient 4 0 = 1 / 3 := by
  norm_num [sharpCoefficient]

theorem quartic_one_eighth_coefficient : sharpCoefficient 4 (1 / 8) = 1 / 6 := by
  norm_num [sharpCoefficient]

theorem quartic_one_eighth_descent
    {H canonicalHeight fieldDisc truncatedCount heightError discConstant vojtaConstant : ℝ}
    (hheight : H / 4 - heightError ≤ canonicalHeight)
    (hdisc : fieldDisc ≤ (3 / 4) * truncatedCount + discConstant)
    (hvojta : CanonicalFieldVojtaInput canonicalHeight fieldDisc (1 / 8) H vojtaConstant) :
    (1 / 6) * H ≤ truncatedCount +
      (4 / 3) * (heightError + discConstant + vojtaConstant) := by
  have h := canonical_field_descent (n := 4) (by decide)
    (H := H) (canonicalHeight := canonicalHeight) (fieldDisc := fieldDisc)
    (truncatedCount := truncatedCount) (beta := 1 / 8)
    (heightError := heightError) (discConstant := discConstant) (vojtaConstant := vojtaConstant)
    (by norm_num; linarith [hheight])
    (by norm_num; exact hdisc) hvojta
  norm_num [sharpCoefficient] at h
  exact h

/-- A single constant applies only because every premise already has constants
independent of the moving point and its lift field. No quantifiers are exchanged. -/
theorem canonical_field_descent_uniform {T : Type*} {n : ℕ} (hn : 1 < n)
    (H canonicalHeight fieldDisc truncatedCount : T → ℝ)
    (beta heightError discConstant vojtaConstant : ℝ)
    (hheight : ∀ t, (((n : ℝ) - 3) / n) * H t - heightError ≤ canonicalHeight t)
    (hdisc : ∀ t, fieldDisc t ≤ (((n : ℝ) - 1) / n) * truncatedCount t + discConstant)
    (hvojta : ∀ t, CanonicalFieldVojtaInput (canonicalHeight t) (fieldDisc t)
      beta (H t) vojtaConstant) :
    ∃ C : ℝ, ∀ t, sharpCoefficient n beta * H t ≤ truncatedCount t + C := by
  exact ⟨((n : ℝ) / ((n : ℝ) - 1)) * (heightError + discConstant + vojtaConstant),
    fun t => canonical_field_descent hn (hheight t) (hdisc t) (hvojta t)⟩

end ArithCoh.Parshin.FermatTameNormalization
