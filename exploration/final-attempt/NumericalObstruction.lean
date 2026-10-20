import DefectAlgebra

/-!
# A scalar obstruction to deriving the missing comparison from upper estimates

This is a counterexample only at the level of real-number inequalities. No
number field, elliptic curve, theta region, or Corollary 3.12 data is claimed to
realize these values. It separates the hypotheses already used in numerical
assembly from the missing comparison. In particular, it is not a counterexample
to ABC or to the published Corollary 3.12.
-/

namespace Iut.DefectRoute.FinalAttempt

/-- The scalar hypotheses of the existing numerical assembly, excluding its
pilot comparison `h1`. All conclusions about this structure concern scalars. -/
structure ScalarUpperCertificate (ℓ d D Q S T P DF E e lg : ℝ) : Prop where
  seven_le : 7 ≤ ℓ
  one_le_degree : 1 ≤ d
  different_nonneg : 0 ≤ D
  pilot_nonneg : 0 ≤ Q
  primes_nonneg : 0 ≤ S
  small_primes_nonneg : 0 ≤ T
  arch_nonneg : 0 ≤ P
  arch_le_two : P ≤ 2
  base_arithmetic_nonneg : 0 ≤ DF
  log_nonneg : 0 ≤ lg
  log_le_prime : lg ≤ ℓ
  ramification_lower : 552960 * ℓ ≤ e
  ramification_le_budget : e ≤ E
  step_ii : D ≤ DF + 2 * lg + 21
  step_iii : S ≤ 2 * d * DF + 5 + lg
  prime_counting : 2 * T ≤ 3 * E

/-- The cutoff is the genuine numerical formula with degree one and prime seven. -/
def cutoff : ℝ := 552960 * 7

/-- A scalar pilot growing with any proposed fixed error constant. -/
def scalarQ (C : ℝ) : ℝ := 1000000000 * (C + 1)

/-- Positive part of the original envelope for the displayed scalar inputs.
Here `S = log 7`, `T = log(eStar * 7)`, and `P = log π`. -/
noncomputable def scalarU : ℝ :=
  Real.log 7 + 12 * Real.log cutoff + 3 * Real.log Real.pi

/-- A scalar upper output satisfying the old upper bound by equality. -/
noncomputable def scalarR (C : ℝ) : ℝ := scalarU - (7 + 1) * scalarQ C / 24

private lemma log_seven_nonneg : 0 ≤ Real.log 7 :=
  Real.log_nonneg (by norm_num)

private lemma log_seven_le_seven : Real.log 7 ≤ 7 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7)
  linarith

private lemma log_cutoff_nonneg : 0 ≤ Real.log cutoff :=
  Real.log_nonneg (by norm_num [cutoff])

private lemma log_cutoff_le_cutoff : Real.log cutoff ≤ cutoff := by
  have h := Real.log_le_sub_one_of_pos (by norm_num [cutoff] : (0 : ℝ) < cutoff)
  linarith

lemma scalarU_le_fifty_million : scalarU ≤ 50000000 := by
  unfold scalarU
  have h7 := log_seven_le_seven
  have hN := log_cutoff_le_cutoff
  have hP := Iut.log_pi_le_two
  norm_num [cutoff] at hN ⊢
  linarith

/-- Even with natural logarithms and the prescribed degree-one cutoff, all the
scalar upper-certificate hypotheses hold for every nonnegative fixed `C`. -/
theorem scalar_certificate (C : ℝ) (hC : 0 ≤ C) :
    ScalarUpperCertificate 7 1 0 (scalarQ C) (Real.log 7) (Real.log cutoff)
      (Real.log Real.pi) 0 (cutoff + 2) cutoff (Real.log 7) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, log_seven_nonneg,
    log_cutoff_nonneg, Iut.log_pi_nonneg, Iut.log_pi_le_two, by norm_num,
    log_seven_nonneg, log_seven_le_seven, by norm_num [cutoff], by linarith,
    ?_, ?_, ?_⟩
  · unfold scalarQ
    positivity
  · linarith [log_seven_nonneg]
  · linarith
  · have h := log_cutoff_le_cutoff
    norm_num [cutoff] at h ⊢
    linarith

/-- The scalar local upper estimate holds by equality. -/
theorem scalar_local_upper (C : ℝ) :
    scalarR C ≤ scalarU - (7 + 1) * scalarQ C / 24 := le_rfl

/-- No fixed nonnegative `C` makes the missing comparison a consequence of
these scalar upper bounds: the pilot can grow while all upper inputs stay fixed. -/
theorem scalar_comparison_fails (C : ℝ) (hC : 0 ≤ C) :
    ¬ (-(scalarQ C / (2 * 7)) ≤ scalarR C + C * 7 ^ 2) := by
  intro hc
  unfold scalarR scalarQ at hc
  nlinarith [scalarU_le_fifty_million]

/-- The same values also violate the proposed numerical height consequence,
despite satisfying every scalar assembly hypothesis other than the comparison. -/
theorem scalar_height_bound_fails (C : ℝ) (hC : 0 ≤ C) :
    ¬ (scalarQ C / 6 ≤ (1 + 20 * 1 / 7) * 0 + 20 * (cutoff + 2) +
      4 * 7 * (C * 7 ^ 2) / (7 ^ 2 + 7 - 12)) := by
  unfold scalarQ cutoff
  norm_num
  linarith

/-- A single named obstruction package: valid scalar upper estimates and an
explicit failure of the proposed comparison, without asserting realization. -/
theorem upper_certificate_does_not_supply_comparison (C : ℝ) (hC : 0 ≤ C) :
    ScalarUpperCertificate 7 1 0 (scalarQ C) (Real.log 7) (Real.log cutoff)
      (Real.log Real.pi) 0 (cutoff + 2) cutoff (Real.log 7) ∧
    scalarR C ≤ scalarU - (7 + 1) * scalarQ C / 24 ∧
    ¬ (-(scalarQ C / (2 * 7)) ≤ scalarR C + C * 7 ^ 2) :=
  ⟨scalar_certificate C hC, scalar_local_upper C, scalar_comparison_fails C hC⟩

end Iut.DefectRoute.FinalAttempt
