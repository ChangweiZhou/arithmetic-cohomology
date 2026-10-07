import RequestProject.Parshin.PrymSeparatingRR.Pipeline
import RequestProject.Parshin.PrymTorsionBudget.FullPacket
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymSeparatingRR
open PrymArakelovSeparating

/-- Matches the existing torsion convention exactly on the 63-root census. -/
theorem repository_torsion_identity (h a : SeparatingRoots → ℝ) (h₂ a₂ : ℝ) :
    PrymTorsionBudget.averagedTorsion (fun i => h i-a i) (h₂-a₂) =
      localTorsion (2/21) h a h₂ a₂ := by
  unfold PrymTorsionBudget.averagedTorsion localTorsion
  rw [separating_root_census]
  norm_num

/-- The symmetric-square determinant convention accounts for the entire log2
term. No source/target metric equality is inferred from rank alone. -/
theorem symmetric_source_budget {I : Type*} [Fintype I]
    (hcard : Fintype.card I = 63) (h : I → ℝ) (h₂ : ℝ) :
    -h₂+(2/63)*(∑ i, (3*h i-(1/2)*Real.log 2)) = localBudget (2/21) h h₂ := by
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, hcard, nsmul_eq_mul, localBudget]
  ring

/-- Reindexing the actual repository bosonization packet preserves the torsion
combination, including its factor of two for unsquared norm logs. -/
theorem spectral_torsion_bridge (e : Fin 63 ≃ SeparatingRoots)
    (h a : SeparatingRoots → ℝ) (h₂ a₂ : ℝ) :
    PrymTorsionBudget.spectralCombination (2*(h₂-a₂))
      (fun i => 2*(h (e i)-a (e i))) = localTorsion (2/21) h a h₂ a₂ := by
  simp only [PrymTorsionBudget.spectralCombination, localTorsion]
  simp only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [e.sum_comp (fun i => h i-a i)]

/-- Consumer of the individual bosonization equations for the actual positive
normalized ratio; no arbitrary function is substituted for the partition ratio. -/
theorem actual_partition_bosonization (e : Fin 63 ≃ SeparatingRoots)
    (h a : SeparatingRoots → ℝ) (h₂ a₂ b₄ b₈ D P Z₂ : ℝ) (Z : Fin 63 → ℝ)
    (hp₂ : 0 < Z₂) (hp : ∀ i, 0 < Z i)
    (ht₂ : 2*(h₂-a₂) = b₈-D/2+P/2+Real.log Z₂)
    (ht : ∀ i, 2*(h (e i)-a (e i)) = b₄-D/2+P/2+Real.log (Z i)) :
    localTorsion (2/21) h a h₂ a₂ = (6*b₄-b₈)/2-(5/4)*D+
      (1/2)*Real.log (PrymTorsionBudget.normalizedPartitionRatio P Z₂ Z) := by
  have hb := PrymTorsionBudget.spectral_bosonization (2*(h₂-a₂)) b₄ b₈ D P Z₂
    (fun i => 2*(h (e i)-a (e i))) Z hp₂ hp ht₂ ht
  rw [spectral_torsion_bridge] at hb
  simpa only [div_eq_mul_inv, mul_comm, one_mul] using hb

/-- Separating expansion for the actual normalized partition product, from
individual bosonization inputs. Positivity is supplied for the actual factors. -/
theorem actual_partition_expansion {X : Type*} {l : Filter X}
    (e : Fin 63 ≃ SeparatingRoots) {L h₂ a₂ D P Z₂ : X → ℝ}
    {h a : SeparatingRoots → X → ℝ} {Z : Fin 63 → X → ℝ} (b₄ b₈ : ℝ)
    (hrho : LogExpansion l L (fun x => localTorsion (2/21)
      (fun i => h i x) (fun i => a i x) (h₂ x) (a₂ x)) (-(7/9)) (15/7))
    (hD : LogExpansion l L D (-(4/9)) 0)
    (hp₂ : ∀ᶠ x in l, 0 < Z₂ x) (hp : ∀ᶠ x in l, ∀ i, 0 < Z i x)
    (ht₂ : ∀ᶠ x in l, 2*(h₂ x-a₂ x) = b₈-D x/2+P x/2+Real.log (Z₂ x))
    (ht : ∀ᶠ x in l, ∀ i, 2*(h (e i) x-a (e i) x) =
      b₄-D x/2+P x/2+Real.log (Z i x)) :
    LogExpansion l L (fun x => Real.log
      (PrymTorsionBudget.normalizedPartitionRatio (P x) (Z₂ x) (fun i => Z i x)))
      (-(8/3)) (30/7) := by
  apply partition_log_expansion ((6*b₄-b₈)/2) hrho hD
  filter_upwards [hp₂, hp, ht₂, ht] with x hp₂ hp ht₂ ht
  exact actual_partition_bosonization e (fun i => h i x) (fun i => a i x)
    (h₂ x) (a₂ x) b₄ b₈ (D x) (P x) (Z₂ x) (fun i => Z i x) hp₂ hp ht₂ ht

end ArithCoh.Parshin.PrymSeparatingRR
