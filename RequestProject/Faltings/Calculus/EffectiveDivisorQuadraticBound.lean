import RequestProject.Faltings.RRVariation
import Mathlib.Tactic

/-!
# Faltings 1984 §8 p.422: quadratic bound for an effective divisor

After base extension a degree-d effective horizontal divisor is a sum
D = Σ S_i of d sections. Faltings uses:
* section adjunction: (S_i,S_i) + (S_i,omega) = 0;
* Hodge: (S_i-S_j,S_i-S_j) <= 0, as differences have degree zero.

We prove (D,D) + d*(D,omega) >= 0 from these independent
hypotheses. The global geometric base-change/decomposition step remains
open and is NOT part of this finite-section algebra lemma.

Reuse the existing additive symmetric intersection interface, rather than
declaring the desired p.422 inequality as a supplied structure field.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings

/-- The p.422 finite matrix core. Negativity of section differences and
the adjunction diagonal identity imply the effective quadratic bound. -/
theorem sectionMatrix_effective_quadratic_nonneg
    {ι : Type*} [Fintype ι]
    (M : ι → ι → ℝ) (K : ι → ℝ)
    (hDifference : ∀ i j, M i i + M j j - 2 * M i j ≤ 0)
    (hAdjunction : ∀ i, M i i + K i = 0) :
    0 ≤ (∑ i : ι, ∑ j : ι, M i j) +
      (Fintype.card ι : ℝ) * (∑ i : ι, K i) := by
  let n : ℝ := Fintype.card ι
  have hrow (a : ι → ℝ) :
      (∑ i : ι, ∑ _j : ι, a i) = n * (∑ i : ι, a i) := by
    calc
      _ = ∑ i : ι, n * a i := by
        apply Finset.sum_congr rfl
        intro i _
        simp [n, Finset.sum_const, nsmul_eq_mul]
      _ = n * (∑ i : ι, a i) := by rw [Finset.mul_sum]
  have hleft : (∑ i : ι, ∑ j : ι, (M i i + M j j)) =
      2 * n * (∑ i : ι, M i i) := by
    rw [show (∑ i : ι, ∑ j : ι, (M i i + M j j)) =
        (∑ i : ι, ∑ j : ι, M i i) +
        (∑ i : ι, ∑ j : ι, M j j) by
          simp only [Finset.sum_add_distrib]]
    rw [hrow (fun i => M i i)]
    have hcol : (∑ i : ι, ∑ j : ι, M j j) =
        n * (∑ j : ι, M j j) := by
      calc
        _ = ∑ j : ι, ∑ i : ι, M j j := Finset.sum_comm
        _ = n * (∑ j : ι, M j j) := hrow (fun j => M j j)
    rw [hcol]
    ring
  have hright : (∑ i : ι, ∑ j : ι, 2 * M i j) =
      2 * (∑ i : ι, ∑ j : ι, M i j) := by
    calc
      _ = ∑ i : ι, 2 * (∑ j : ι, M i j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ = 2 * (∑ i : ι, ∑ j : ι, M i j) := by rw [Finset.mul_sum]
  have hsum :
      (∑ i : ι, ∑ j : ι, (M i i + M j j)) ≤
        (∑ i : ι, ∑ j : ι, 2 * M i j) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    linarith [hDifference i j]
  rw [hleft, hright] at hsum
  have hAdj : (∑ i : ι, K i) = -(∑ i : ι, M i i) := by
    calc
      _ = ∑ i : ι, -M i i := by
        apply Finset.sum_congr rfl
        intro i _
        linarith [hAdjunction i]
      _ = _ := by rw [Finset.sum_neg_distrib]
  rw [hAdj]
  dsimp only [n] at hsum ⊢
  nlinarith

private theorem intersection_sum_left
    {G ι : Type*} [AddCommGroup G]
    (I : AdditiveIntersection G) (T : Finset ι) (S : ι → G) (b : G) :
    I.pair (∑ i ∈ T, S i) b = ∑ i ∈ T, I.pair (S i) b := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [I.zero_left]
  | @insert a T ha ih => simp [ha, I.add_left, ih]

private theorem intersection_sum_right
    {G ι : Type*} [AddCommGroup G]
    (I : AdditiveIntersection G) (T : Finset ι) (S : ι → G) (b : G) :
    I.pair b (∑ i ∈ T, S i) = ∑ i ∈ T, I.pair b (S i) := by
  rw [I.symm, intersection_sum_left I T S b]
  apply Finset.sum_congr rfl
  intro i _
  exact I.symm (S i) b

/-- Faltings 1984 p.422, conditional on original geometric adjunction and
Hodge input but NOT conditional on the target quadratic inequality. -/
theorem effective_section_sum_quadratic_nonneg
    {G ι : Type*} [AddCommGroup G] [Fintype ι]
    (I : AdditiveIntersection G) (S : ι → G) (ω : G)
    (hAdjunction : ∀ i,
      I.pair (S i) (S i) + I.pair (S i) ω = 0)
    (hHodge : ∀ i j,
      I.pair (S i - S j) (S i - S j) ≤ 0) :
    0 ≤ I.pair (∑ i : ι, S i) (∑ i : ι, S i) +
      (Fintype.card ι : ℝ) * I.pair (∑ i : ι, S i) ω := by
  have hMatrix : ∀ i j,
      I.pair (S i) (S i) + I.pair (S j) (S j) -
        2 * I.pair (S i) (S j) ≤ 0 := by
    intro i j
    have hExpand : I.pair (S i - S j) (S i - S j) =
        I.pair (S i) (S i) + I.pair (S j) (S j) -
          2 * I.pair (S i) (S j) := by
      rw [I.sub_left, I.sub_right, I.sub_right, I.symm (S j) (S i)]
      ring
    have hh := hHodge i j
    rw [hExpand] at hh
    exact hh
  have hNumeric := sectionMatrix_effective_quadratic_nonneg
    (fun i j => I.pair (S i) (S j))
    (fun i => I.pair (S i) ω) hMatrix hAdjunction
  have hSumSq :
      I.pair (∑ i : ι, S i) (∑ i : ι, S i) =
        ∑ i : ι, ∑ j : ι, I.pair (S i) (S j) := by
    rw [intersection_sum_left I Finset.univ S]
    apply Finset.sum_congr rfl
    intro i _
    exact intersection_sum_right I Finset.univ S (S i)
  have hSumOmega :
      I.pair (∑ i : ι, S i) ω =
        ∑ i : ι, I.pair (S i) ω :=
    intersection_sum_left I Finset.univ S ω
  rw [hSumSq, hSumOmega]
  exact hNumeric

end ArithCoh.Faltings.Calculus
