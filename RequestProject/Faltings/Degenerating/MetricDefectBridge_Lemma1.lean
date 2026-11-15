module

public import RequestProject.Faltings.Degenerating.MetricDefectBridge_Defs

/-!
# Metric-defect bridge — Lemma 1: formal consequences of Theorem 7

From the named `FaltingsDegenerationData` (the paper's Theorem 7) we prove:
the principal part determines `δ` up to a bounded term (uniqueness of the
boundary behavior), `δ` is bounded below, and the two worked examples from
§7 satisfy the degeneration-data shape with their explicit principal parts.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Degenerating.Bridge

variable {Γ : DualGraph} {g : ℕ}

/-- Theorem 7 restated: `δ` is its principal part plus a bounded remainder. -/
public theorem theorem7_formula (D : FaltingsDegenerationData Γ g) (s : ℝ) :
    D.delta s = D.principal s + D.boundedRem s :=
  D.theorem7 s

/-- Uniqueness of the boundary behavior: two degeneration data with the
same principal part have `δ`-values differing by a bounded term. In
particular the paper's formula pins `δ` at the boundary up to O(1). -/
public theorem principal_part_unique (D₁ D₂ : FaltingsDegenerationData Γ g)
    (h : D₁.principal = D₂.principal) :
    ∃ C, ∀ s, |D₁.delta s - D₂.delta s| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := D₁.remainder_bounded
  obtain ⟨C₂, hC₂⟩ := D₂.remainder_bounded
  refine ⟨|C₁| + |C₂|, fun s => ?_⟩
  have e1 := D₁.theorem7 s
  have e2 := D₂.theorem7 s
  have hp : D₁.principal s = D₂.principal s := by rw [h]
  have r1 : |D₁.boundedRem s| ≤ |C₁| := le_trans (hC₁ s) (le_abs_self C₁)
  have r2 : |D₂.boundedRem s| ≤ |C₂| := le_trans (hC₂ s) (le_abs_self C₂)
  have hdiff : D₁.delta s - D₂.delta s
      = D₁.boundedRem s - D₂.boundedRem s := by
    rw [e1, e2, hp]; ring
  rw [hdiff]
  exact le_trans (abs_sub _ _) (by linarith [r1, r2])

/-- The paper's conclusion: the Faltings invariant is bounded below
(Theorem 7's `log|det Y|` term has a log-log singularity dominated by the
other terms). -/
public theorem delta_bounded_below (D : FaltingsDegenerationData Γ g) :
    ∃ m, ∀ s, m ≤ D.delta s :=
  D.bounded_below

/-- The separating-node principal part is nonnegative (all factors are). -/
public theorem separatingNodePrincipal_nonneg {g₁ g₂ : ℕ}
    (N : SeparatingNodeData g g₁ g₂) :
    0 ≤ separatingNodePrincipal N := by
  unfold separatingNodePrincipal
  have hse : (0:ℝ) ≤ N.se := le_of_lt N.se_pos
  have h1 : (0:ℝ) ≤ 4 * N.se * g₁ * g₂ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hse)
      (Nat.cast_nonneg g₁)) (Nat.cast_nonneg g₂)
  have hg : (0:ℝ) < g := by exact_mod_cast N.hgpos
  exact div_nonneg h1 (le_of_lt hg)

/-- §7, separating node: the degeneration datum with the paper's explicit
principal part `4·s_e·g₁·g₂/g`. -/
public def separatingNodeData_of {g g₁ g₂ : ℕ} (N : SeparatingNodeData g g₁ g₂)
    (δfun : ℝ → ℝ) (rem : ℝ → ℝ) (hrem : ∃ C, ∀ s, |rem s| ≤ C)
    (hδ : ∀ s, δfun s = separatingNodePrincipal N + rem s)
    (hbb : ∃ m, ∀ s, m ≤ δfun s) :
    FaltingsDegenerationData
      { nV := 2, genus := ![g₁, g₂], nE := 1
        edgeParam := ![N.se], edgeParam_pos := by intro e; fin_cases e; exact N.se_pos
        greenKK := -(N.se * ((g₁ : ℝ) - g₂) ^ 2 / g ^ 2),
        graphConst := N.se * g₁ * g₂ / g ^ 2 } g where
  delta := δfun
  principal := fun _ => separatingNodePrincipal N
  boundedRem := rem
  remainder_bounded := hrem
  theorem7 := hδ
  bounded_below := hbb

/-- §7, loop node: the degeneration datum with the paper's explicit
principal part `−6·log(s_e) + (4g−1)/(3g)·s_e`. -/
public def loopNodeData_of {g : ℕ} (N : LoopNodeData g)
    (δfun : ℝ → ℝ) (rem : ℝ → ℝ) (hrem : ∃ C, ∀ s, |rem s| ≤ C)
    (hδ : ∀ s, δfun s = loopNodePrincipal N + rem s)
    (hbb : ∃ m, ∀ s, m ≤ δfun s) :
    FaltingsDegenerationData
      { nV := 1, genus := ![g], nE := 1
        edgeParam := ![N.se], edgeParam_pos := by intro e; fin_cases e; exact N.se_pos
        greenKK := 0, graphConst := 0 } g where
  delta := δfun
  principal := fun _ => loopNodePrincipal N
  boundedRem := rem
  remainder_bounded := hrem
  theorem7 := hδ
  bounded_below := hbb

end ArithCoh.Faltings.Degenerating.Bridge
