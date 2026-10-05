module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.BigOperators
public import Lean.Elab.Tactic.Omega

/-!
# Primitive multipoint comparison (Parshin draft, 2026-10-04)

This file proves the numerical deductions in the first source, before the Frey
specializations. Geometric/analytic input identities are explicit hypotheses:
no arithmetic Noether theorem, Riemann surface, or arithmetic surface is postulated
as a new axiom. In particular `noether` below is a predicate, not a proved
geometric theorem. All constants use the exact real logarithms in the source.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ArithCoh.Parshin

def comparisonConstant (g : ℝ) : ℝ := 4 * g * Real.log 2 - 2 * g * Real.log Real.pi

/-- The numerical normalization from Proposition 1.1. Its geometric realization
is an external input, made visible in every theorem using it. -/
def noether (g h e Δ δ : ℝ) : Prop :=
  12 * h = e + Δ + δ - 4 * g * Real.log (2 * Real.pi)

theorem log_two_pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi := by
  rw [Real.log_mul (by norm_num) (ne_of_gt Real.pi_pos)]

/-- Section 2: the Hodge-index gap, with the intersection expansion supplied. -/
theorem point_gap {g h e square : ℝ}
    (hexpand : square = e - 4 * g * (g - 1) * h) (hindex : square ≤ 0) :
    4 * g * (g - 1) * h = e + (-square) ∧
      0 ≤ -square ∧ e ≤ 4 * g * (g - 1) * h := by
  constructor
  · linarith
  constructor <;> linarith

/-- Arithmetic degree and Hadamard comparison cancel all cotangent metrics.
`D`, `s`, `r` are respectively the finite degrees, log cotangent norms, and
log inverse radii after averaging over embeddings. -/
theorem metric_cancellation {g : ℕ} {h ℓ I : ℝ} {D s r p : Fin g → ℝ}
    (hdegree : h = (∑ j, p j) + ℓ - I)
    (hpoint : ∀ j, p j = D j - s j)
    (hdet : ℓ ≤ -(g : ℝ) / 2 * Real.log Real.pi + ∑ j, (s j + r j)) :
    h ≤ (∑ j, D j) - I + (∑ j, r j) - (g : ℝ) / 2 * Real.log Real.pi := by
  have hp : (∑ j, p j) = (∑ j, D j) - ∑ j, s j := by
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib]
  rw [Finset.sum_add_distrib] at hdet
  linarith

/-- Theorem 5.1: the primitive self-intersection comparison, retaining the
actual witness cost and the signed delta invariant. -/
theorem bmy_cost {g h e Δ δ E : ℝ} (hN : noether g h e Δ δ)
    (hH : h ≤ E - g / 2 * Real.log Real.pi) :
    e ≤ 12 * E - Δ - δ + comparisonConstant g := by
  unfold noether at hN
  rw [log_two_pi] at hN
  unfold comparisonConstant
  linarith

/-- Multipoint cost from a pointwise finite bound; the true cokernel has a
favorable sign and is only discarded at this step. -/
theorem cost_of_pointwise_bound {g : ℕ} {D : Fin g → ℝ} {I R B : ℝ}
    (hD : ∀ j, D j ≤ B) (hI : 0 ≤ I) (hR : R ≤ (g : ℝ) * Real.log 2) :
    (∑ j, D j) - I + R ≤ (g : ℝ) * (B + Real.log 2) := by
  have hs : (∑ j, D j) ≤ (g : ℝ) * B := by
    calc
      (∑ j, D j) ≤ ∑ _j : Fin g, B := Finset.sum_le_sum (fun j _ => hD j)
      _ = (g : ℝ) * B := by simp
  nlinarith

/-- Riemann--Hurwitz arithmetic used in Lemma 5.3. The existence and degree
formula of a Belyi map are separate geometric inputs. -/
theorem belyi_degree {g n r : ℤ} (hr : 3 ≤ r) (hRH : 2 * g - 2 = n - r) :
    2 * g + 1 ≤ n ∧ 2 * g - 2 < n := by omega

def belyiHeightBound (g n : ℝ) : ℝ :=
  2 * g * n ^ 3 + 3 * g * n ^ 2 * Real.log 2 + g * Real.log 2
    - g / 2 * Real.log Real.pi

def belyiSumBound (g n : ℝ) : ℝ :=
  24 * g * n ^ 3 + 36 * g * n ^ 2 * Real.log 2 + 16 * g * Real.log 2
    - 2 * g * Real.log Real.pi

/-- Corollary 5.5, height part, after finite-place/model and analytic inputs. -/
theorem belyi_height {g n h E : ℝ}
    (hE : E ≤ g * (3 * n ^ 2 * Real.log 2 + 2 * n ^ 3 + Real.log 2))
    (hH : h ≤ E - g / 2 * Real.log Real.pi) : h ≤ belyiHeightBound g n := by
  unfold belyiHeightBound
  nlinarith

/-- Corollary 5.5, exact signed sum. -/
theorem belyi_sum {g n h e Δ δ : ℝ} (hN : noether g h e Δ δ)
    (hH : h ≤ belyiHeightBound g n) : e + Δ + δ ≤ belyiSumBound g n := by
  unfold noether at hN
  rw [log_two_pi] at hN
  unfold belyiHeightBound at hH
  unfold belyiSumBound
  linarith

theorem belyi_coarse {g n h e Δ δ δabs : ℝ} (hN : noether g h e Δ δ)
    (hH : h ≤ belyiHeightBound g n) (hΔ : 0 ≤ Δ) (hδ : -δ ≤ δabs) :
    e ≤ belyiSumBound g n + δabs := by
  have := belyi_sum hN hH
  linarith

/-- Theorem 6.1, before division, including the positive-part replacement. -/
theorem absorb_numerator {g h e Δ δ δabs d E β a b c t : ℝ}
    (hN : noether g h e Δ δ) (hH : h ≤ E - g / 2 * Real.log Real.pi)
    (hE : E ≤ β * e + a * Δ + b * δabs + c * d + t)
    (hΔ : 0 ≤ Δ) (hδ : -δ ≤ δabs) :
    (1 - 12 * β) * e ≤ max (12 * a - 1) 0 * Δ + (12 * b + 1) * δabs
      + 12 * c * d + 12 * t + comparisonConstant g := by
  have hc := bmy_cost hN hH
  have hm : (12 * a - 1) * Δ ≤ max (12 * a - 1) 0 * Δ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ
  nlinarith

/-- The strict threshold is checked before division. -/
theorem absorb {g h e Δ δ δabs d E β a b c t : ℝ}
    (hN : noether g h e Δ δ) (hH : h ≤ E - g / 2 * Real.log Real.pi)
    (hE : E ≤ β * e + a * Δ + b * δabs + c * d + t)
    (hΔ : 0 ≤ Δ) (hδ : -δ ≤ δabs) (hβ : β < 1 / 12) :
    e ≤ max (12 * a - 1) 0 / (1 - 12 * β) * Δ
      + (12 * b + 1) / (1 - 12 * β) * δabs + 12 * c / (1 - 12 * β) * d
      + (12 * t + comparisonConstant g) / (1 - 12 * β) := by
  have hp : 0 < 1 - 12 * β := by linarith
  have hn := absorb_numerator hN hH hE hΔ hδ
  calc
    e ≤ (max (12*a-1) 0 * Δ + (12*b+1)*δabs + 12*c*d + 12*t
        + comparisonConstant g) / (1-12*β) := by
      apply (le_div_iff₀ hp).2
      simpa only [mul_comm e] using hn
    _ = _ := by field_simp; ring

/-- At the critical value the coefficient of `e` disappears exactly. -/
theorem critical_coefficient : (1 - 12 * (1 / 12 : ℝ)) = 0 := by norm_num

/-- Finite degree and archimedean norm shift together under rational scaling. -/
theorem scaling_cancellation (finite arch shift : ℝ) :
    (finite + shift) - (arch + shift) = finite - arch := by ring

end ArithCoh.Parshin
