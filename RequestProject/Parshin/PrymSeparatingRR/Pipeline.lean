import RequestProject.Parshin.PrymSeparatingRR.Partition
import RequestProject.Parshin.PrymSeparatingRR.Units
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymSeparatingRR
open PrymArakelovSeparating

/-- Conditional pipeline from the individual trace and extending RR comparisons.
None of its hypotheses contains the desired rho, Q or corrected-budget slope.
The Hodge expansions remain the explicit upstream analytic producers. -/
theorem separating_rr_pipeline {X : Type*} {l : Filter X}
    {L ordinaryHodge δ a₁ a₂ h₂ e₂ D ρ Q : X → ℝ}
    {a h e : SeparatingRoots → X → ℝ} (Ctrace cscalar Cbos : ℝ)
    (hH : LogExpansion l L ordinaryHodge 0 0)
    (hδ : LogExpansion l L δ (8/3) 0)
    (htrace : ∀ᶠ x in l, 12*a₁ x = 12*ordinaryHodge x+δ x+Ctrace)
    (he₂ : LogExpansion l L e₂ 0 0)
    (htarget : ∀ᶠ x in l, 12*a₂ x = 156*a₁ x-12*L x+e₂ x)
    (he : ∀ i, LogExpansion l L (e i) 0 0)
    (hroot : ∀ i, ∀ᶠ x in l, 12*a i x = 12*a₁ x+e i x)
    (hh : ∀ i, LogExpansion l L (h i) 0 (toricLogWeight i))
    (hh₂ : LogExpansion l L h₂ (4/3) 0)
    (hrho : ∀ᶠ x in l, ρ x = localTorsion (2/21)
      (fun i => h i x) (fun i => a i x) (h₂ x) (a₂ x))
    (hscalar : ∀ᶠ x in l, D x = (cscalar-δ x)/6)
    (hbos : ∀ᶠ x in l, ρ x = Cbos-(5/4)*D x+(1/2)*Real.log (Q x)) :
    LogExpansion l L ρ (-(7/9)) (15/7) ∧
    LogExpansion l L (fun x => Real.log (Q x)) (-(8/3)) (30/7) ∧
    LogExpansion l L (fun x => localBudget (2/21) (fun i => h i x) (h₂ x)-ρ x)
      (-(5/9)) 0 := by
  have ha₁ := untwisted_quillen Ctrace hH hδ htrace
  have ha₂ := target_twelfth_quillen ha₁ he₂ htarget
  have ha : ∀ i, LogExpansion l L (a i) (2/9) 0 :=
    fun i => root_twelfth_quillen ha₁ (he i) (hroot i)
  have ht := expansion_congr (torsion_expansion hh ha hh₂ ha₂)
    (hrho.mono (fun _ hx => hx.symm))
  refine ⟨ht, partition_log_expansion Cbos ht (scalar_expansion cscalar hδ hscalar) hbos, ?_⟩
  apply expansion_congr (quillen_budget_expansion ha ha₂)
  filter_upwards [hrho] with x hx
  rw [hx, corrected_budget_identity]

/-- Period-normalized individual partition coefficients provide an independent
cross-check; this uses their actual logarithms, not a definition of the ratio. -/
theorem partition_crosscheck {X : Type*} {l : Filter X} {L z₂ : X → ℝ}
    {z : SeparatingRoots → X → ℝ}
    (hz : ∀ i, LogExpansion l L (z i) (-(2/3)) (2*toricLogWeight i))
    (hz₂ : LogExpansion l L z₂ (-(4/3)) 0) :
    LogExpansion l L (fun x => (2/21)*(∑ i, z i x)-z₂ x) (-(8/3)) (30/7) := by
  have hs := expansion_sum hz
  have hb : (∑ i : SeparatingRoots, 2*toricLogWeight i) = 45 := by
    rw [← Finset.mul_sum, toric_weight_sum]; norm_num
  rw [hb] at hs
  norm_num [SeparatingRoots] at hs
  have ht := logExpansion_sub (logExpansion_smul hs (2/21)) hz₂
  norm_num at ht
  simpa only [Fintype.sum_sum_type] using ht

end ArithCoh.Parshin.PrymSeparatingRR
