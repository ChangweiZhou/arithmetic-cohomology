module
public import RequestProject.Parshin.FermatTameNormalization.SharperDescent
public import RequestProject.Parshin.FermatTameNormalization.TameCounting

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.FermatTameNormalization

/-- Compose the gcd-based local field cost with the sharper canonical-height
consumer. Number-field realization of the local cost and the global correction
are still explicit hypotheses. No desired final discriminant bound is an input. -/
theorem canonical_descent_from_tame_data {V : Type*} [Fintype V]
    {n : ℕ} (hn : 1 < n) (m : V → ℕ) (weight : V → ℝ)
    (hw : ∀ v, 0 ≤ weight v)
    {H canonicalHeight fieldDisc beta heightError correction
      discConstant vojtaConstant : ℝ}
    (hheight : (((n : ℝ) - 3) / n) * H - heightError ≤ canonicalHeight)
    (hglobal : fieldDisc = (∑ v, tameFieldMass n (m v) (weight v)) + correction)
    (hcorrection : correction ≤ discConstant)
    (hvojta : CanonicalFieldVojtaInput canonicalHeight fieldDisc beta H vojtaConstant) :
    sharpCoefficient n beta * H ≤ (∑ v, contactMass (m v) (weight v)) +
      ((n : ℝ) / ((n : ℝ) - 1)) * (heightError + discConstant + vojtaConstant) := by
  have hdisc := global_tame_field_upper (by omega : 0 < n) m weight hw hglobal hcorrection
  exact canonical_field_descent hn hheight hdisc hvojta

/-- An arithmetic-discriminant point-height input retains its entire signed
defect after sharp descent. The local normalization proof supplies no cancellation. -/
theorem arithmetic_canonical_descent_with_defect {n : ℕ} (hn : 1 < n)
    {H canonicalHeight fieldDisc arithmeticDisc defect truncatedCount beta
      heightError discConstant vojtaConstant : ℝ}
    (hheight : (((n : ℝ) - 3) / n) * H - heightError ≤ canonicalHeight)
    (hdisc : fieldDisc ≤ (((n : ℝ) - 1) / n) * truncatedCount + discConstant)
    (hdefect : arithmeticDisc = fieldDisc + defect)
    (hvojta : canonicalHeight ≤ arithmeticDisc + beta * H + vojtaConstant) :
    sharpCoefficient n beta * H ≤ truncatedCount +
      ((n : ℝ) / ((n : ℝ) - 1)) * (heightError + discConstant + vojtaConstant + defect) := by
  have hv : CanonicalFieldVojtaInput canonicalHeight fieldDisc beta H
      (vojtaConstant + defect) := by
    unfold CanonicalFieldVojtaInput
    rw [hdefect] at hvojta
    linarith
  have h := canonical_field_descent hn hheight hdisc hv
  convert h using 1 <;> ring

end ArithCoh.Parshin.FermatTameNormalization
