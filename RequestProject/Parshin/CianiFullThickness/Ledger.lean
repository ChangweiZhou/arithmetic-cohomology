module
public import RequestProject.Parshin.CianiFullThickness.Constants
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiFullThickness

/-- One-sided elliptic budget consumes the proved denominator bound and the
modular estimate; actual modular identities remain explicit inputs. -/
theorem elliptic_budget (h d A j : ℝ)
    (hheight : 12*h = d+A)
    (hmod : A ≤ Real.log (1+|j|)+14)
    (hlog : Real.log (1+|j|) ≤ d/2+Real.log 512001) :
    12*h ≤ (3/2)*d+B := by unfold B; linarith

/-- Selected three quotients only: no estimate for all six is needed. -/
theorem height_budget (h D0 : ℝ) (he d : Fin 3 → ℝ)
    (hiso : h ≤ (∑ i, he i)+Real.log 8/2)
    (hell : ∀ i, 12*he i ≤ (3/2)*d i+B)
    (hfinite : ∑ i, d i ≤ 2*D0) : 12*h ≤ 3*D0+CH := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hell i)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  norm_num at hs
  unfold B CH at *
  linarith

theorem signed_noether_budget (W h D0 D1 δ : ℝ)
    (hh : 12*h ≤ 3*D0+CH)
    (hN : 12*h = W+D0+D1+δ-12*Real.log (2*Real.pi)) :
    W+D1+δ ≤ 2*D0+CH+12*Real.log (2*Real.pi) := by linarith

theorem full_thickness_budget (W h D0 D1 δ : ℝ)
    (hh : 12*h ≤ 3*D0+CH)
    (hN : 12*h = W+D0+D1+δ-12*Real.log (2*Real.pi))
    (hδ : ArithCoh.Parshin.CompletionCompactType.L3 ≤ δ) :
    W+D1 ≤ 2*D0+CW ∧ W+D1 < 2*D0+192 := by
  have hc := constant_accounting
  have hs := signed_noether_budget W h D0 D1 δ hh hN
  constructor
  · linarith
  · linarith [CW_lt_192]

theorem original_targets (W h D0 D1 δ : ℝ)
    (h0 : 0 ≤ D0) (h1 : 0 ≤ D1) (hh : 12*h ≤ 3*D0+CH)
    (hN : 12*h = W+D0+D1+δ-12*Real.log (2*Real.pi))
    (hδ : ArithCoh.Parshin.CompletionCompactType.L3 ≤ δ) :
    3*h-((D0+D1)+δ) < 100 ∧ W-3*((D0+D1)+δ) < 420 := by
  have hW := (full_thickness_budget W h D0 D1 δ hh hN hδ).2
  constructor
  · linarith [CH_lt_94, lower_wall_cost]
  · linarith [lower_wall_cost]
end ArithCoh.Parshin.CianiFullThickness
