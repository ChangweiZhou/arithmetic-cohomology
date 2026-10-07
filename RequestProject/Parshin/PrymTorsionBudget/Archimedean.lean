import RequestProject.Parshin.PrymTorsionBudget.Bosonization

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymTorsionBudget

/-!
Actual finite summation of the fiberwise analytic consumers. The finite
index set records the chosen archimedean convention; no real/complex
multiplicities or identification of its cardinality with the arithmetic
degree are inserted. Every geometric bosonization formula and analytic
estimate remains an explicit fiberwise input.
-/

variable {S : Type*} [Fintype S]

/-- The normalized root combination commutes with finite archimedean
summation, including the factor one half in the spectral torsions. -/
theorem spectralCombination_sum (logT₂ : S → ℝ) (logT : S → Fin 63 → ℝ) :
    spectralCombination (∑ σ, logT₂ σ) (fun η => ∑ σ, logT σ η) =
      ∑ σ, spectralCombination (logT₂ σ) (logT σ) := by
  unfold spectralCombination
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_div, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Summing the individual target identities produces the universal
constant multiplied by the actual number of indexed fibers. -/
theorem integrated_bosonization_target_sum
    (logT₂ DAr P Z₂ : S → ℝ) (b₈ : ℝ)
    (h₂ : ∀ σ, 0 < Z₂ σ)
    (hT₂ : ∀ σ, logT₂ σ = b₈ - DAr σ / 2 + P σ / 2 + Real.log (Z₂ σ)) :
    (∑ σ, logT₂ σ) = (Fintype.card S : ℝ) * b₈ -
      (∑ σ, DAr σ) / 2 + (∑ σ, P σ) / 2 + Real.log (∏ σ, Z₂ σ) := by
  rw [Real.log_prod (fun σ _ => (h₂ σ).ne')]
  simp_rw [hT₂]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The same summation is performed separately for every root, so the
global partition of that root is the product of its fiber partitions. -/
theorem integrated_bosonization_root_sum
    (logT Z : S → Fin 63 → ℝ) (DAr P : S → ℝ) (b₄ : ℝ)
    (hZ : ∀ σ η, 0 < Z σ η)
    (hT : ∀ σ η,
      logT σ η = b₄ - DAr σ / 2 + P σ / 2 + Real.log (Z σ η)) :
    ∀ η, (∑ σ, logT σ η) = (Fintype.card S : ℝ) * b₄ -
      (∑ σ, DAr σ) / 2 + (∑ σ, P σ) / 2 + Real.log (∏ σ, Z σ η) := by
  intro η
  rw [Real.log_prod (fun σ _ => (hZ σ η).ne')]
  simp_rw [hT]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The period normalization and root partitions have exactly the same
product normalization after finite summation; positivity is essential. -/
theorem normalizedPartitionRatio_log_sum
    (P Z₂ : S → ℝ) (Z : S → Fin 63 → ℝ)
    (h₂ : ∀ σ, 0 < Z₂ σ) (hZ : ∀ σ η, 0 < Z σ η) :
    Real.log (normalizedPartitionRatio (∑ σ, P σ)
      (∏ σ, Z₂ σ) (fun η => ∏ σ, Z σ η)) =
      ∑ σ, Real.log (normalizedPartitionRatio (P σ) (Z₂ σ) (Z σ)) := by
  have h₂prod : 0 < ∏ σ, Z₂ σ := Finset.prod_pos (fun σ _ => h₂ σ)
  have hZprod : ∀ η, 0 < ∏ σ, Z σ η :=
    fun η => Finset.prod_pos (fun σ _ => hZ σ η)
  have hroot : ∀ η, Real.log (∏ σ, Z σ η) = ∑ σ, Real.log (Z σ η) :=
    fun η => Real.log_prod (fun σ _ => (hZ σ η).ne')
  have hfiber : ∀ σ,
      Real.log (normalizedPartitionRatio (P σ) (Z₂ σ) (Z σ)) =
        (5 / 2) * P σ + (2 / 21) * (∑ η, Real.log (Z σ η)) -
          Real.log (Z₂ σ) := by
    intro σ
    rw [log_normalizedPartitionRatio _ _ _ (h₂ σ) (hZ σ),
      log_partitionRatio _ _ (h₂ σ) (hZ σ)]
    ring
  rw [log_normalizedPartitionRatio _ _ _ h₂prod hZprod,
    log_partitionRatio _ _ h₂prod hZprod,
    Real.log_prod (fun σ _ => (h₂ σ).ne')]
  simp_rw [hroot, hfiber]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

/-- This is equality of the positive normalized partition functions
themselves, rather than merely equality of their logarithmic ledgers. -/
theorem normalizedPartitionRatio_product
    (P Z₂ : S → ℝ) (Z : S → Fin 63 → ℝ)
    (h₂ : ∀ σ, 0 < Z₂ σ) (hZ : ∀ σ η, 0 < Z σ η) :
    normalizedPartitionRatio (∑ σ, P σ)
      (∏ σ, Z₂ σ) (fun η => ∏ σ, Z σ η) =
      ∏ σ, normalizedPartitionRatio (P σ) (Z₂ σ) (Z σ) := by
  apply Real.log_injOn_pos
    (normalizedPartitionRatio_pos _ _ _
      (Finset.prod_pos (fun σ _ => h₂ σ))
      (fun η => Finset.prod_pos (fun σ _ => hZ σ η)))
    (Finset.prod_pos (fun σ _ => normalizedPartitionRatio_pos _ _ _ (h₂ σ) (hZ σ)))
  rw [normalizedPartitionRatio_log_sum P Z₂ Z h₂ hZ,
    Real.log_prod (fun σ _ => (normalizedPartitionRatio_pos _ _ _ (h₂ σ) (hZ σ)).ne')]

/-- The actual fiberwise integrated identities derive the global formula.
In particular both b constants, not just the period term, are multiplied
by the number of fibers. -/
theorem spectral_bosonization_global
    (logT₂ DAr P Z₂ : S → ℝ) (logT Z : S → Fin 63 → ℝ) (b₄ b₈ : ℝ)
    (h₂ : ∀ σ, 0 < Z₂ σ) (hZ : ∀ σ η, 0 < Z σ η)
    (hT₂ : ∀ σ, logT₂ σ = b₈ - DAr σ / 2 + P σ / 2 + Real.log (Z₂ σ))
    (hT : ∀ σ η,
      logT σ η = b₄ - DAr σ / 2 + P σ / 2 + Real.log (Z σ η)) :
    (∑ σ, spectralCombination (logT₂ σ) (logT σ)) =
      (Fintype.card S : ℝ) * ((6 * b₄ - b₈) / 2) -
        (5 / 4) * (∑ σ, DAr σ) +
        Real.log (normalizedPartitionRatio (∑ σ, P σ)
          (∏ σ, Z₂ σ) (fun η => ∏ σ, Z σ η)) / 2 := by
  rw [← spectralCombination_sum]
  have h := spectral_bosonization (∑ σ, logT₂ σ)
    ((Fintype.card S : ℝ) * b₄) ((Fintype.card S : ℝ) * b₈)
    (∑ σ, DAr σ) (∑ σ, P σ) (∏ σ, Z₂ σ)
    (fun η => ∑ σ, logT σ η) (fun η => ∏ σ, Z σ η)
    (Finset.prod_pos (fun σ _ => h₂ σ))
    (fun η => Finset.prod_pos (fun σ _ => hZ σ η))
    (integrated_bosonization_target_sum logT₂ DAr P Z₂ b₈ h₂ hT₂)
    (integrated_bosonization_root_sum logT Z DAr P b₄ hZ hT)
  rw [h]
  ring

/-- A general spectral ledger sums to a single positive product. The
constants may vary across fibers; no uniform estimate has been assumed. -/
theorem spectral_ledger_sum (rho C DAr Q : S → ℝ)
    (hQ : ∀ σ, 0 < Q σ)
    (hρ : ∀ σ, rho σ = C σ - (5 / 4) * DAr σ + Real.log (Q σ) / 2) :
    (∑ σ, rho σ) = (∑ σ, C σ) - (5 / 4) * (∑ σ, DAr σ) +
      Real.log (∏ σ, Q σ) / 2 := by
  rw [Real.log_prod (fun σ _ => (hQ σ).ne')]
  simp_rw [hρ]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_div, ← Finset.mul_sum]

/-- Fiber estimates can vary without changing their useful one-sided
direction: upper scalar determinants and lower partitions give lower
control of the summed analytic correction. -/
theorem spectral_varying_lower_bound_sum (rho C DAr U A Q : S → ℝ)
    (hQ : ∀ σ, 0 < Q σ)
    (hρ : ∀ σ, rho σ = C σ - (5 / 4) * DAr σ + Real.log (Q σ) / 2)
    (hD : ∀ σ, DAr σ ≤ U σ) (hpartition : ∀ σ, Real.exp (-A σ) ≤ Q σ) :
    (∑ σ, C σ) - (5 / 4) * (∑ σ, U σ) - (∑ σ, A σ) / 2 ≤
      ∑ σ, rho σ := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun σ _ =>
    spectral_lower_bound (rho σ) (C σ) (DAr σ) (U σ) (A σ) (Q σ)
      (hQ σ) (hρ σ) (hD σ) (hpartition σ))
  simpa only [Finset.sum_sub_distrib, Finset.sum_div, ← Finset.mul_sum] using h

/-- Uniform fiber estimates retain the archimedean count explicitly. -/
theorem spectral_uniform_lower_bound_sum (rho DAr Q : S → ℝ) (C U A : ℝ)
    (hQ : ∀ σ, 0 < Q σ)
    (hρ : ∀ σ, rho σ = C - (5 / 4) * DAr σ + Real.log (Q σ) / 2)
    (hD : ∀ σ, DAr σ ≤ U) (hpartition : ∀ σ, Real.exp (-A) ≤ Q σ) :
    (Fintype.card S : ℝ) * (C - (5 / 4) * U - A / 2) ≤
      ∑ σ, rho σ := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun σ _ =>
    spectral_lower_bound (rho σ) C (DAr σ) U A (Q σ)
      (hQ σ) (hρ σ) (hD σ) (hpartition σ))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

/-- This corollary consumes the individual bosonization formulas rather
than inserting the desired global torsion bound as a hypothesis. -/
theorem bosonized_uniform_lower_bound_sum
    (logT₂ DAr P Z₂ : S → ℝ) (logT Z : S → Fin 63 → ℝ) (b₄ b₈ U A : ℝ)
    (h₂ : ∀ σ, 0 < Z₂ σ) (hZ : ∀ σ η, 0 < Z σ η)
    (hT₂ : ∀ σ, logT₂ σ = b₈ - DAr σ / 2 + P σ / 2 + Real.log (Z₂ σ))
    (hT : ∀ σ η,
      logT σ η = b₄ - DAr σ / 2 + P σ / 2 + Real.log (Z σ η))
    (hD : ∀ σ, DAr σ ≤ U)
    (hpartition : ∀ σ, Real.exp (-A) ≤ normalizedPartitionRatio (P σ) (Z₂ σ) (Z σ)) :
    (Fintype.card S : ℝ) * ((6 * b₄ - b₈) / 2 - (5 / 4) * U - A / 2) ≤
      ∑ σ, spectralCombination (logT₂ σ) (logT σ) := by
  exact spectral_uniform_lower_bound_sum
    (fun σ => spectralCombination (logT₂ σ) (logT σ)) DAr
    (fun σ => normalizedPartitionRatio (P σ) (Z₂ σ) (Z σ))
    ((6 * b₄ - b₈) / 2) U A
    (fun σ => normalizedPartitionRatio_pos _ _ _ (h₂ σ) (hZ σ))
    (fun σ => spectral_bosonization (logT₂ σ) b₄ b₈ (DAr σ) (P σ) (Z₂ σ)
      (logT σ) (Z σ) (h₂ σ) (hZ σ) (hT₂ σ) (hT σ)) hD hpartition

end ArithCoh.Parshin.PrymTorsionBudget
