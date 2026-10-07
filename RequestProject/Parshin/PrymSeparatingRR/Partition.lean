import RequestProject.Parshin.PrymSeparatingRR.Compatibility
import RequestProject.Parshin.PrymTorsionBudget.Bosonization
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymSeparatingRR
open PrymArakelovSeparating

/-- Residual area is retained in the supplied scalar delta converter. -/
theorem scalar_expansion {X : Type*} {l : Filter X} {L δ D : X → ℝ} (c : ℝ)
    (hδ : LogExpansion l L δ (8/3) 0)
    (hc : ∀ᶠ x in l, D x = (c-δ x)/6) :
    LogExpansion l L D (-(4/9)) 0 := by
  have hs := logExpansion_smul (logExpansion_sub (expansion_const l L c) hδ) (1/6)
  norm_num at hs
  exact expansion_congr hs (hc.mono (by intro x hx; dsimp; linarith))

/-- Solves the exact bosonization identity for the GIVEN positive partition
ratio. The ratio is not defined by the desired expansion. -/
theorem partition_log_expansion {X : Type*} {l : Filter X} {L ρ D Q : X → ℝ} (C : ℝ)
    (hρ : LogExpansion l L ρ (-(7/9)) (15/7))
    (hD : LogExpansion l L D (-(4/9)) 0)
    (hc : ∀ᶠ x in l, ρ x = C-(5/4)*D x+(1/2)*Real.log (Q x)) :
    LogExpansion l L (fun x => Real.log (Q x)) (-(8/3)) (30/7) := by
  have hs := logExpansion_add
    (logExpansion_smul (logExpansion_sub hρ (expansion_const l L C)) 2)
    (logExpansion_smul hD (5/2))
  norm_num at hs
  exact expansion_congr hs (hc.mono (by intro x hx; dsimp; linarith))

/-- Generic logarithmic expansion with negative linear slope implies actual decay. -/
theorem positive_partition_tendsto_zero {X : Type*} {l : Filter X} {L Q : X → ℝ}
    {a b : ℝ} (hL : Tendsto L l atTop)
    (hQ : ∀ᶠ x in l, 0 < Q x) (he : LogExpansion l L (fun x => Real.log (Q x)) a b)
    (ha : a < 0) : Tendsto Q l (𝓝 0) := by
  have ht := Real.tendsto_exp_atBot.comp
    (negative_ratio_tendsto_atBot hL (logExpansion_ratio hL he) ha)
  exact ht.congr' (hQ.mono (by intro x hx; exact Real.exp_log hx))

theorem no_positive_partition_lower {X : Type*} {l : Filter X} [l.NeBot]
    {Q : X → ℝ} (ht : Tendsto Q l (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    ¬ ∀ᶠ x in l, c ≤ Q x := by
  intro hb
  obtain ⟨x, hx, hy⟩ := (hb.and (ht.eventually (eventually_lt_nhds hc))).exists
  exact (not_lt_of_ge hx) hy

/-- O(1) in logarithm gives two-sided positive comparability, not convergence. -/
theorem renormalized_partition_bounds {X : Type*} {l : Filter X} {L Q : X → ℝ}
    {a b : ℝ} (hQ : ∀ᶠ x in l, 0 < Q x)
    (he : LogExpansion l L (fun x => Real.log (Q x)) a b) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᶠ x in l, c ≤ Real.exp (-a*L x-b*Real.log (L x))*Q x ∧
        Real.exp (-a*L x-b*Real.log (L x))*Q x ≤ C := by
  obtain ⟨K, hK, hb⟩ := he
  refine ⟨Real.exp (-K), Real.exp K, Real.exp_pos _,
    Real.exp_le_exp.mpr (by linarith), ?_⟩
  filter_upwards [hb, hQ] with x hx hp
  have heq : Real.exp (-a*L x-b*Real.log (L x))*Q x =
      Real.exp (Real.log (Q x)-a*L x-b*Real.log (L x)) := by
    calc
      _ = Real.exp (-a*L x-b*Real.log (L x))*Real.exp (Real.log (Q x)) := by
        rw [Real.exp_log hp]
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  have hr := abs_le.mp (show |Real.log (Q x)-a*L x-b*Real.log (L x)| ≤ K from hx)
  exact ⟨Real.exp_le_exp.mpr hr.1, Real.exp_le_exp.mpr hr.2⟩

/-- A radius satisfying |t|=exp(-L) identifies the renormalization with
|t|^a L^(-b). This is a complex-radius identity, never a finite thickness. -/
theorem radius_renormalization (r L Q a b : ℝ) (hL : 0 < L)
    (hr : r = Real.exp (-L)) :
    Real.rpow r a*Real.rpow L (-b)*Q =
      Real.exp (-a*L-b*Real.log L)*Q := by
  simp only [Real.rpow_eq_pow]
  rw [hr, Real.rpow_def_of_pos (Real.exp_pos _ ), Real.log_exp,
    Real.rpow_def_of_pos hL, ← Real.exp_add]
  congr 2
  ring

/-- Actual repository partition normalization, including the period factor. -/
theorem normalized_ratio_log (P Z₂ : ℝ) (Z : Fin 63 → ℝ)
    (h₂ : 0 < Z₂) (hZ : ∀ i, 0 < Z i) :
    Real.log (PrymTorsionBudget.normalizedPartitionRatio P Z₂ Z) =
      (5/2)*P+(2/21)*(∑ i, Real.log (Z i))-Real.log Z₂ := by
  rw [PrymTorsionBudget.log_normalizedPartitionRatio P Z₂ Z h₂ hZ,
    PrymTorsionBudget.log_partitionRatio Z₂ Z h₂ hZ]
  ring

end ArithCoh.Parshin.PrymSeparatingRR
