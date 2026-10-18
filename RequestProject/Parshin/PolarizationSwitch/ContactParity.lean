import Mathlib.Tactic

/-! Arithmetic of an *already normalized* smooth double-conic chart at an
odd unramified place. Geometry supplies contact = m/2 and tame different =
(m mod 2)/2. We prove the numerical consequences, not these geometric inputs.
Weights include the normalized logarithmic residue norm. -/
set_option autoImplicit false
open scoped BigOperators
namespace ArithCoh.Parshin.PolarizationSwitch.ContactParity

def contact (m : ℕ) : ℚ := (m : ℚ)/2
def quadraticDifferent (m : ℕ) : ℚ := ((m % 2 : ℕ) : ℚ)/2
def retainedScore (m : ℕ) : ℚ := contact m - (9/4)*quadraticDifferent m

theorem euclidean_decomposition (m : ℕ) : 2*(m/2)+m%2 = m := by omega

theorem parity_ledger (m : ℕ) :
    retainedScore m = (m/2 : ℕ) - (5/8 : ℚ)*(m%2 : ℕ) := by
  have hm : (m : ℚ) = 2*(m/2 : ℕ)+(m%2 : ℕ) := by
    exact_mod_cast (euclidean_decomposition m).symm
  unfold retainedScore contact quadraticDifferent
  rw [hm]
  ring

theorem even_contact_unpaid (r : ℕ) :
    contact (2*r) = r ∧ quadraticDifferent (2*r) = 0 ∧ retainedScore (2*r) = r := by
  simp [contact, quadraticDifferent, retainedScore]

theorem odd_contact_account (r : ℕ) : retainedScore (2*r+1) = (r : ℚ)-5/8 := by
  rw [parity_ledger]
  have hd : (2*r+1)/2 = r := by omega
  have hm : (2*r+1)%2 = 1 := by omega
  rw [hd, hm]
  norm_num

theorem first_four_orders : retainedScore 1 = -5/8 ∧ retainedScore 2 = 1 ∧
    retainedScore 3 = 3/8 ∧ retainedScore 4 = 2 := by
  norm_num [retainedScore, contact, quadraticDifferent]

theorem weighted_parity_ledger {ι : Type*} [Fintype ι] (w : ι → ℚ) (m : ι → ℕ) :
    ∑ v, w v * retainedScore (m v) =
      ∑ v, w v*(m v/2 : ℕ) - (5/8)*∑ v, w v*(m v%2 : ℕ) := by
  simp_rw [parity_ledger]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- More simple zeros make this selected signed account more negative. -/
theorem simple_zero_total {ι : Type*} [Fintype ι] (w : ι → ℚ) :
    ∑ v, w v*retainedScore 1 = (-5/4)*∑ v, w v*contact 1 := by
  norm_num [retainedScore, contact, quadraticDifferent]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- An arbitrary order of even contact is compatible with zero quadratic
different in this arithmetic model. This is not a curve-existence theorem. -/
theorem even_scores_unbounded (bound : ℕ) :
    ∃ m : ℕ, quadraticDifferent m = 0 ∧ (bound : ℚ) < retainedScore m := by
  refine ⟨2*(bound+1), (even_contact_unpaid _).2.1, ?_⟩
  rw [(even_contact_unpaid _).2.2]
  push_cast
  linarith

/-- The even part changes with the discarded square, while parity does not. -/
theorem square_witness_parity (a z : ℤ) : (a+2*z)%2 = a%2 := by omega

theorem valuation_retains_square (vSigma vR vZ : ℤ)
    (valuation_identity : vSigma = vR+2*vZ) :
    vSigma%2 = vR%2 ∧ vSigma-vR = 2*vZ := by
  constructor
  · rw [valuation_identity]; exact square_witness_parity _ _
  · omega

/-- Common product-formula weights cancel the square witness globally;
they impose no one-sided local bound on its individual orders. -/
theorem product_formula_square_balance {ι : Type*} [Fintype ι]
    (w vSigma vR vZ : ι → ℝ) (hv : ∀ v, vSigma v = vR v+2*vZ v)
    (product_formula : ∑ v, w v*vZ v = 0) :
    ∑ v, w v*vSigma v = ∑ v, w v*vR v := by
  simp_rw [hv, mul_add, ← mul_assoc, Finset.sum_add_distrib]
  have h : (∑ v, w v*2*vZ v) = 2*∑ v, w v*vZ v := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [h, product_formula]
  ring

/-- Same measured contact, two distinct signed finite accounts. The signed
remainder of a global cycle or BMY score remains a separate quantity. -/
theorem same_family_two_accounts (H S : ℝ) :
    H-(9/4)*H = (-5/4)*H ∧
      (7/3)*H-(S-S/4) = (7/3)*H-3*S/4 := by constructor <;> ring

theorem signed_remainder_changes_sign (known : ℝ) :
    ∃ negative positive : ℝ, known+negative < 0 ∧ 0 < known+positive := by
  exact ⟨-known-1, -known+1, by linarith, by linarith⟩

/-- Only the arithmetic conclusion of Riemann--Hurwitz is internalized here.
The connected degree-four cover and 28 distinct tame branch points are inputs. -/
theorem biquadratic_RH_genus (g : ℤ) (RH : 2*g-2 = -8+2*(12+16)) : g = 25 := by omega

end ArithCoh.Parshin.PolarizationSwitch.ContactParity
