module
public import RequestProject.Parshin.PrymTripodGreen.Conductance
public import RequestProject.Parshin.PrymCoverDiagnostics.ClosedFormula

/-! Exact sums of the reciprocal conductance eigenvalues of the actual
64-center tripod network. The closed formulas are consequences of its finite
spectrum, not inputs asserting a Green kernel or an admissible invariant. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymTripodGreen
open PrymCoverDiagnostics

@[simp] private theorem f3_one_ne_zero : (1 : Fin 3) ≠ 0 := by decide
@[simp] private theorem f3_two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
@[simp] private theorem f3_two_ne_one : (2 : Fin 3) ≠ 1 := by decide
@[simp] private theorem f4_one_ne_zero : (1 : Fin 4) ≠ 0 := by decide
@[simp] private theorem f4_two_ne_zero : (2 : Fin 4) ≠ 0 := by decide
@[simp] private theorem f4_three_ne_zero : (3 : Fin 4) ≠ 0 := by decide

def spectralTotal (ell : Fin 3 → ℝ) : ℝ :=
  ∑ k : TripodDeck, reciprocalWeight ell k

def spectralTail (ell : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ k : TripodDeck, if tripodCoordinate k i = 0 then reciprocalWeight ell k else 0

/-- The three nonzero choices in every active coordinate give the
multiplicities 3, 9, and 27. This finite identity does not require positivity. -/
theorem spectralTotal_support_formula (ell : Fin 3 → ℝ) :
    spectralTotal ell =
      3 * (1 / (1 / ell 0) + 1 / (1 / ell 1) + 1 / (1 / ell 2)) +
      9 * (1 / (1 / ell 0 + 1 / ell 1) +
        1 / (1 / ell 0 + 1 / ell 2) + 1 / (1 / ell 1 + 1 / ell 2)) +
      27 * (1 / (1 / ell 0 + 1 / ell 1 + 1 / ell 2)) := by
  norm_num [spectralTotal, reciprocalWeight, tripodEigenvalue, tripodCoordinate,
    Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

theorem spectralTail_zero_support_formula (ell : Fin 3 → ℝ) :
    spectralTail ell 0 =
      3 / (1 / ell 1) + 3 / (1 / ell 2) + 9 / (1 / ell 1 + 1 / ell 2) := by
  norm_num [spectralTail, reciprocalWeight, tripodEigenvalue, tripodCoordinate,
    Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

theorem spectralTail_one_support_formula (ell : Fin 3 → ℝ) :
    spectralTail ell 1 =
      3 / (1 / ell 0) + 3 / (1 / ell 2) + 9 / (1 / ell 0 + 1 / ell 2) := by
  norm_num [spectralTail, reciprocalWeight, tripodEigenvalue, tripodCoordinate,
    Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

theorem spectralTail_two_support_formula (ell : Fin 3 → ℝ) :
    spectralTail ell 2 =
      3 / (1 / ell 0) + 3 / (1 / ell 1) + 9 / (1 / ell 0 + 1 / ell 1) := by
  norm_num [spectralTail, reciprocalWeight, tripodEigenvalue, tripodCoordinate,
    Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

private theorem reciprocal_sum_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / (1 / a + 1 / b) = a * b / (a + b) := by
  have hs : 1 / a + 1 / b ≠ 0 :=
    ne_of_gt (add_pos (one_div_pos.mpr ha) (one_div_pos.mpr hb))
  field_simp [ha.ne', hb.ne', hs, (add_pos ha hb).ne']
  ring

private theorem reciprocal_sum_three {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1 / (1 / a + 1 / b + 1 / c) = a * b * c / (a * b + a * c + b * c) := by
  have hs : 1 / a + 1 / b + 1 / c ≠ 0 :=
    ne_of_gt (add_pos (add_pos (one_div_pos.mpr ha) (one_div_pos.mpr hb))
      (one_div_pos.mpr hc))
  have hp : a * b + a * c + b * c ≠ 0 := by positivity
  field_simp [ha.ne', hb.ne', hc.ne', hs, hp]
  ring

theorem spectralTotal_eq_tripodF0 (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i) :
    spectralTotal ell = tripodF0 (ell 0) (ell 1) (ell 2) := by
  rw [spectralTotal_support_formula,
    reciprocal_sum_two (hell 0) (hell 1), reciprocal_sum_two (hell 0) (hell 2),
    reciprocal_sum_two (hell 1) (hell 2),
    reciprocal_sum_three (hell 0) (hell 1) (hell 2)]
  simp only [one_div, inv_inv]
  unfold tripodF0
  ring

theorem spectralTail_zero_add_eq_tripodFa (ell : Fin 3 → ℝ)
    (hell : ∀ i, 0 < ell i) :
    spectralTail ell 0 + 15 * ell 0 = tripodFa (ell 0) (ell 1) (ell 2) := by
  rw [spectralTail_zero_support_formula]
  have hp := reciprocal_sum_two (hell 1) (hell 2)
  unfold tripodFa
  simp only [div_eq_mul_inv, inv_inv, one_mul] at hp ⊢
  rw [hp]
  ring

theorem spectralTail_one_add_eq_tripodFa (ell : Fin 3 → ℝ)
    (hell : ∀ i, 0 < ell i) :
    spectralTail ell 1 + 15 * ell 1 = tripodFa (ell 1) (ell 0) (ell 2) := by
  rw [spectralTail_one_support_formula]
  have hp := reciprocal_sum_two (hell 0) (hell 2)
  unfold tripodFa
  simp only [div_eq_mul_inv, inv_inv, one_mul] at hp ⊢
  rw [hp]
  ring

theorem spectralTail_two_add_eq_tripodFa (ell : Fin 3 → ℝ)
    (hell : ∀ i, 0 < ell i) :
    spectralTail ell 2 + 15 * ell 2 = tripodFa (ell 2) (ell 0) (ell 1) := by
  rw [spectralTail_two_support_formula]
  have hp := reciprocal_sum_two (hell 0) (hell 1)
  unfold tripodFa
  simp only [div_eq_mul_inv, inv_inv, one_mul] at hp ⊢
  rw [hp]
  ring

/-- Counting the tails on which a character survives is interchangeable with
summing its contribution to each of the three tail spectra. -/
theorem spectral_surviving_tail_sum (ell : Fin 3 → ℝ) :
    (∑ k : TripodDeck,
      (∑ i : Fin 3, if tripodCoordinate k i = 0 then (1 : ℝ) else 0) *
        reciprocalWeight ell k) = ∑ i : Fin 3, spectralTail ell i := by
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  rfl

/-- The reciprocal-eigenvalue identity collapses the squared Fourier terms
arising in the resistance-gradient integral. -/
theorem spectral_gradient_sum (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i) :
    (∑ i : Fin 3,
      (∑ k : TripodDeck,
        if tripodCoordinate k i = 0 then 0 else (reciprocalWeight ell k) ^ 2) / ell i) =
      spectralTotal ell := by
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm]
  unfold spectralTotal
  apply Finset.sum_congr rfl
  intro k _
  calc
    (∑ i : Fin 3,
      (if tripodCoordinate k i = 0 then 0 else reciprocalWeight ell k ^ 2) / ell i) =
        reciprocalWeight ell k ^ 2 * tripodEigenvalue ell k := by
      unfold tripodEigenvalue
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring
    _ = reciprocalWeight ell k *
        (reciprocalWeight ell k * tripodEigenvalue ell k) := by ring
    _ = reciprocalWeight ell k := by
      rw [reciprocalWeight_mul_eigenvalue ell hell]
      by_cases hk : k = 0 <;> simp [hk, reciprocalWeight]

end ArithCoh.Parshin.PrymTripodGreen
