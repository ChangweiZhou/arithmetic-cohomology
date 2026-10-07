import RequestProject.Parshin.PrymFixedModelRealization.TraitComparisonNumberField
import RequestProject.Parshin.PrymFixedModelRealization.Closure

/-!
# Constants uniform over the specialization number field

The number field may vary with the parameter. Compact metric constants and
the fixed model's finite Weil coefficients are chosen before either the
integer parameter or the number field. No extension-degree bound is used.
-/

noncomputable section
set_option autoImplicit false
open scoped NumberField

namespace ArithCoh.Parshin.PrymFixedModelRealization
open PrymDoubleConic

variable {D H A K : Type*} [AddCommGroup D] [PartialOrder D]
  [IsOrderedAddMonoid D] [Field K] [DecidableEq H]
  {C : NormalCartierAtlas D H A K} (Q : FixedCartierComparisons C)

/-- The same constants work over ALL finite number-field extensions,
including independently chosen extensions at different parameters. -/
theorem numberField_section_noether_closure
    (norm delta : InfinityTail → ℝ) (hNorm : Continuous norm)
    (hPositive : ∀ r, 0 < norm r) (hDelta : Continuous delta)
    (constant : ℝ) :
    ∃ CH CD CW CS : ℝ, ∀ (L : Type) [Field L] [NumberField L],
      ∀ (n : ℕ) (hn : 12 ≤ n)
      (T : NumberFieldSectionLift L Q.toFixedComparisonModel n hn) (W : ℝ),
      (12 * realizedHodgeHeight T.toSpecialization norm hn =
        W + T.toSpecialization.mass .boundary +
          delta (infinityParameter n hn) + constant) →
      |realizedHodgeHeight T.toSpecialization norm hn - 3 * Real.log (n : ℝ)| ≤ CH ∧
      |T.toSpecialization.mass .boundary - 26 * Real.log (n : ℝ)| ≤ CD ∧
      |W - 10 * Real.log (n : ℝ)| ≤ CW ∧
      |W - (5/13 : ℝ) * T.toSpecialization.mass .boundary| ≤ CS ∧
      W ≤ (5/13 : ℝ) * T.toSpecialization.mass .boundary + CS := by
  obtain ⟨CN, hCN⟩ := compact_log_norm_bound hNorm hPositive
  obtain ⟨Cdelta, hCdelta⟩ := compact_delta_bound hDelta
  let M := Q.toFixedComparisonModel
  let CH := M.errorConstant .hodge + CN
  let CD := M.errorConstant .boundary + boundaryLogConstant
  let CW := 12 * CH + CD + Cdelta + |constant|
  let CS := 12 * CH + (18/13 : ℝ) * CD + Cdelta + |constant|
  refine ⟨CH, CD, CW, CS, ?_⟩
  intro L _ _ n hn T W hNoether
  have hh := realizedHodgeHeight_error T.toSpecialization hn norm CN hCN
  have hd := fixed_model_boundary_error n hn T.toSpecialization
  have hw := noether_fixed_family_error hNoether hh hd
    (hCdelta (infinityParameter n hn))
  have hs := noether_slope_error hNoether hh hd
    (hCdelta (infinityParameter n hn))
  refine ⟨hh, hd, hw, hs, ?_⟩
  have hUpper := (abs_le.mp hs).2
  dsimp [CS] at hUpper ⊢
  linarith only [hUpper]

end ArithCoh.Parshin.PrymFixedModelRealization
