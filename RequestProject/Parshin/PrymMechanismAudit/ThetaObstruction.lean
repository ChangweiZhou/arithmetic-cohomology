import RequestProject.Parshin.PrymTorsionBudget.Bosonization
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymMechanismAudit

/-- Actual normalized partition formula stays positive when all given
integrated partition factors are positive, including at a modular zero.
No curve, nonspeciality, or theta integral is constructed by this consumer. -/
theorem positive_partition_at_modular_zero (P Z₂ χ R : ℝ) (Z : Fin 63 → ℝ)
    (h₂ : 0<Z₂) (hZ : ∀ i, 0<Z i) (hχ : χ=0) (n : ℕ) (hn : n≠0) :
    PrymTorsionBudget.normalizedPartitionRatio P Z₂ Z ≠ χ^n*R := by
  have hp := PrymTorsionBudget.normalizedPartitionRatio_pos P Z₂ Z h₂ hZ
  rw [hχ, zero_pow hn, zero_mul]
  exact ne_of_gt hp

/-- The same zero test applies to the full finite product of positive factors. -/
theorem positive_product_at_modular_zero {I : Type*} [Fintype I]
    (Z : I → ℝ) (χ R : ℝ) (hZ : ∀ i, 0<Z i) (hχ : χ=0)
    (n : ℕ) (hn : n≠0) : (∏ i, Z i) ≠ χ^n*R := by
  rw [hχ, zero_pow hn, zero_mul]
  exact ne_of_gt (Finset.prod_pos (fun i _ => hZ i))

end ArithCoh.Parshin.PrymMechanismAudit
