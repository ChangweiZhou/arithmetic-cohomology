module
public import RequestProject.Parshin.PrymMixed.Minors
set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymMixed
open PrymPair PrymBoundary

/-- A coordinate value cannot occur at three different labels. -/
def AtMostTwo {K : Type*} (a : Fin 8 → K) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → a i=a j → a i ≠ a k

variable {K : Type*} [Field K]

/-- A seven-chart determinant atlas replaces a gcd argument. Every chart
uses only columns of the existing four Pryms. -/
theorem four_minor_nonzero (a : Fin 8 → K) (h : AtMostTwo a) :
    ∃ s : Fin 6 → Fin 6 ⊕ Fin 6, ((fourPacket a).submatrix id s).det ≠ 0 := by
  have apart (i j : Fin 8) (hij : i ≠ j) (he : a i=a j)
      (k : Fin 8) (hik : i ≠ k) (hjk : j ≠ k) : a i-a k ≠ 0 :=
    sub_ne_zero.mpr (h i j k hij hik hjk he)
  by_cases h02 : a 0=a 2
  · by_cases h15 : a 1=a 5
    · refine ⟨Sum.inl,?_⟩
      rw [first_minor,seven_factor_determinant]
      unfold branchDet
      have h10 := apart 1 5 (by decide) h15 0 (by decide) (by decide)
      have h12 := apart 1 5 (by decide) h15 2 (by decide) (by decide)
      have h13 := apart 1 5 (by decide) h15 3 (by decide) (by decide)
      have h14 := apart 1 5 (by decide) h15 4 (by decide) (by decide)
      have h05 := apart 0 2 (by decide) h02 5 (by decide) (by decide)
      have h06 := apart 0 2 (by decide) h02 6 (by decide) (by decide)
      have h07 := apart 0 2 (by decide) h02 7 (by decide) (by decide)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero h10 h12) h13) h14) h05) h06) h07
    · refine ⟨mixedSelection (Sum.inl 4),?_⟩
      rw [mixed_matrix a _ (G₁ a) (fun i => (quartic_columns a i).2.1),← h02,
        common_first_root_determinant,G₁,quartic_evaluation,cubic_factors]
      have h01 := apart 0 2 (by decide) h02 1 (by decide) (by decide)
      have h05 := apart 0 2 (by decide) h02 5 (by decide) (by decide)
      have h06 := apart 0 2 (by decide) h02 6 (by decide) (by decide)
      have h07 := apart 0 2 (by decide) h02 7 (by decide) (by decide)
      exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h15))
        (mul_ne_zero h01 (mul_ne_zero (mul_ne_zero h05 h06) h07))
  · by_cases h05 : a 0=a 5
    · by_cases h12 : a 1=a 2
      · refine ⟨Sum.inr,?_⟩
        rw [second_minor,repair_determinant]
        have h52 := apart 5 0 (by decide) h05.symm 2 (by decide) (by decide)
        have h51 := apart 5 0 (by decide) h05.symm 1 (by decide) (by decide)
        have h53 := apart 5 0 (by decide) h05.symm 3 (by decide) (by decide)
        have h54 := apart 5 0 (by decide) h05.symm 4 (by decide) (by decide)
        have h20 := apart 2 1 (by decide) h12.symm 0 (by decide) (by decide)
        have h26 := apart 2 1 (by decide) h12.symm 6 (by decide) (by decide)
        have h27 := apart 2 1 (by decide) h12.symm 7 (by decide) (by decide)
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero h52 h51) h53) h54) h20) h26) h27
      · refine ⟨mixedSelection (Sum.inr 3),?_⟩
        rw [mixed_matrix a _ (F₂ a) (fun i => (quartic_columns a i).2.2.1),← h05,
          quadratic_swap,common_first_root_determinant,F₂,quartic_evaluation,cubic_factors]
        have h02' := apart 0 5 (by decide) h05 2 (by decide) (by decide)
        have h01 := apart 0 5 (by decide) h05 1 (by decide) (by decide)
        have h03 := apart 0 5 (by decide) h05 3 (by decide) (by decide)
        have h04 := apart 0 5 (by decide) h05 4 (by decide) (by decide)
        exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h12))
          (mul_ne_zero h02' (mul_ne_zero (mul_ne_zero h01 h03) h04))
    · by_cases h12 : a 1=a 2
      · refine ⟨mixedSelection (Sum.inr 4),?_⟩
        rw [mixed_matrix a _ (G₂ a) (fun i => (quartic_columns a i).2.2.2),← h12,
          common_second_root_determinant,G₂,quartic_evaluation,cubic_factors]
        have h15 := apart 1 2 (by decide) h12 5 (by decide) (by decide)
        have h10 := apart 1 2 (by decide) h12 0 (by decide) (by decide)
        have h16 := apart 1 2 (by decide) h12 6 (by decide) (by decide)
        have h17 := apart 1 2 (by decide) h12 7 (by decide) (by decide)
        exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h05))
          (mul_ne_zero h15 (mul_ne_zero (mul_ne_zero h10 h16) h17))
      · by_cases h15 : a 1=a 5
        · refine ⟨mixedSelection (Sum.inl 3),?_⟩
          rw [mixed_matrix a _ (F₁ a) (fun i => (quartic_columns a i).1),← h15,
            quadratic_swap,common_second_root_determinant,F₁,quartic_evaluation,cubic_factors]
          have h10 := apart 1 5 (by decide) h15 0 (by decide) (by decide)
          have h12' := apart 1 5 (by decide) h15 2 (by decide) (by decide)
          have h13 := apart 1 5 (by decide) h15 3 (by decide) (by decide)
          have h14 := apart 1 5 (by decide) h15 4 (by decide) (by decide)
          exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h02))
            (mul_ne_zero h10 (mul_ne_zero (mul_ne_zero h12' h13) h14))
        · refine ⟨coprimeSelection,?_⟩
          rw [coprime_matrix,coprime_determinant]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h02)
            (sub_ne_zero.mpr h05)) (sub_ne_zero.mpr h12)) (sub_ne_zero.mpr h15)
end ArithCoh.Parshin.PrymMixed
