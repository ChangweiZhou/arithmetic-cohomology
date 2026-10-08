module
public import RequestProject.Parshin.FermatVojta.ContactCounting

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.FermatTameNormalization

/-! Exact tame local masses, computed from gcd/contact data. Actual number-field
ramification e=n/gcd and the tame different formula require arithmetic adapters;
these definitions do not assert them. All sums include only boundary contact.
The full Kummer fiber order must not be identified with a selected point order. -/

def contactMass (m : ℕ) (weight : ℝ) : ℝ := if m = 0 then 0 else weight

def tameFieldMass (n m : ℕ) (weight : ℝ) : ℝ :=
  (1 - (Nat.gcd n m : ℝ) / n) * contactMass m weight

def tameTruncatedMass (n m : ℕ) (weight : ℝ) : ℝ :=
  ((Nat.gcd n m : ℝ) / n) * contactMass m weight

def tameMultiplicityMass (n m : ℕ) (weight : ℝ) : ℝ :=
  ((m : ℝ) / n) * weight

def tameRamificationIndex (n m : ℕ) : ℕ := n / Nat.gcd n m

theorem ramification_reciprocal {n : ℕ} (hn : 0 < n) (m : ℕ) :
    1 / (tameRamificationIndex n m : ℝ) = (Nat.gcd n m : ℝ) / n := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hgR : (Nat.gcd n m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left m hn).ne'
  unfold tameRamificationIndex
  rw [Nat.cast_div (Nat.gcd_dvd_left n m) hgR]
  field_simp

theorem tame_local_truncated_identity (n m : ℕ) (weight : ℝ) :
    tameFieldMass n m weight + tameTruncatedMass n m weight = contactMass m weight := by
  unfold tameFieldMass tameTruncatedMass
  ring

theorem tame_local_untruncated_identity {n : ℕ} (hn : 0 < n) (m : ℕ) (weight : ℝ) :
    tameFieldMass n m weight + tameMultiplicityMass n m weight =
      contactMass m weight + (((m : ℝ) - Nat.gcd n m) / n) * contactMass m weight := by
  unfold tameFieldMass tameMultiplicityMass contactMass
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, if_false]
    ring

theorem tame_field_mass_upper {n : ℕ} (hn : 0 < n) (m : ℕ) {weight : ℝ}
    (hw : 0 ≤ weight) :
    tameFieldMass n m weight ≤ (1 - 1 / (n : ℝ)) * contactMass m weight := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hgR : (1 : ℝ) ≤ Nat.gcd n m := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left m hn)
  have hdiv := div_le_div_of_nonneg_right hgR hnR.le
  have hmass : 0 ≤ contactMass m weight := by unfold contactMass; split_ifs <;> positivity
  unfold tameFieldMass
  exact mul_le_mul_of_nonneg_right (by linarith) hmass

theorem tame_field_mass_nonneg {n : ℕ} (hn : 0 < n) (m : ℕ) {weight : ℝ}
    (hw : 0 ≤ weight) : 0 ≤ tameFieldMass n m weight := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hgR : (Nat.gcd n m : ℝ) ≤ n := by exact_mod_cast Nat.gcd_le_left m hn
  have hdiv : (Nat.gcd n m : ℝ) / n ≤ 1 := (div_le_one hnR).mpr hgR
  unfold tameFieldMass
  apply mul_nonneg (sub_nonneg.mpr hdiv)
  unfold contactMass
  split_ifs <;> positivity

theorem tame_excess_bounds {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {weight : ℝ}
    (hw : 0 ≤ weight) :
    0 ≤ (((m : ℝ) - Nat.gcd n m) / n) * weight ∧
      (((m : ℝ) - Nat.gcd n m) / n) * weight ≤ tameMultiplicityMass n m weight := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hgR : (Nat.gcd n m : ℝ) ≤ m := by exact_mod_cast Nat.gcd_le_right n hm
  constructor
  · exact mul_nonneg (div_nonneg (sub_nonneg.mpr hgR) hnR.le) hw
  · unfold tameMultiplicityMass
    apply mul_le_mul_of_nonneg_right _ hw
    exact div_le_div_of_nonneg_right (by have := Nat.cast_nonneg (α := ℝ) (Nat.gcd n m); linarith) hnR.le

theorem tame_truncated_sum_identity {V : Type*} [Fintype V]
    (n : ℕ) (m : V → ℕ) (weight : V → ℝ) :
    (∑ v, tameFieldMass n (m v) (weight v)) +
      (∑ v, tameTruncatedMass n (m v) (weight v)) = ∑ v, contactMass (m v) (weight v) := by
  rw [← Finset.sum_add_distrib]
  simp_rw [tame_local_truncated_identity]

/-- The improved normalized field bound is a consequence of the local gcd
mass and an explicitly bounded excluded-place correction. -/
theorem tame_field_sum_upper {V : Type*} [Fintype V] {n : ℕ} (hn : 0 < n)
    (m : V → ℕ) (weight : V → ℝ) (hw : ∀ v, 0 ≤ weight v) :
    (∑ v, tameFieldMass n (m v) (weight v)) ≤
      (1 - 1 / (n : ℝ)) * ∑ v, contactMass (m v) (weight v) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun v _ => tame_field_mass_upper hn (m v) (hw v))

theorem global_tame_field_upper {V : Type*} [Fintype V] {n : ℕ} (hn : 0 < n)
    (m : V → ℕ) (weight : V → ℝ) (hw : ∀ v, 0 ≤ weight v)
    {fieldDisc correction C : ℝ}
    (hglobal : fieldDisc = (∑ v, tameFieldMass n (m v) (weight v)) + correction)
    (hcorrection : correction ≤ C) :
    fieldDisc ≤ (((n : ℝ) - 1) / n) * ∑ v, contactMass (m v) (weight v) + C := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcoef : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / n := by field_simp <;> ring
  have h := tame_field_sum_upper hn m weight hw
  rw [hcoef] at h
  linarith

end ArithCoh.Parshin.FermatTameNormalization
