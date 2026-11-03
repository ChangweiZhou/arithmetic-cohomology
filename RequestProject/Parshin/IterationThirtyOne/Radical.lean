import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyOne

/-- Distinct prime divisors above a threshold, without multiplicities. -/
def radicalFrom (q n : ℕ) : ℕ := (n.primeFactors.filter (fun p => q ≤ p)).prod id

theorem radicalFrom_pos (q n : ℕ) : 0 < radicalFrom q n := by
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

theorem radicalFrom_dvd (q n : ℕ) : radicalFrom q n ∣ n := by
  apply dvd_trans _ (Nat.prod_primeFactors_dvd n)
  exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)

theorem radicalFrom_le (q : ℕ) {n : ℕ} (hn : n≠0) : radicalFrom q n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (radicalFrom_dvd q n)

theorem radicalFrom_square (q n : ℕ) : radicalFrom q (n^2)=radicalFrom q n := by
  simp only [radicalFrom,Nat.primeFactors_pow n (by decide : 2≠0)]

theorem log_radical_le (q : ℕ) {n : ℕ} (hn : n≠0) {B : ℝ}
    (hb : (n:ℝ) ≤ B) : Real.log (radicalFrom q n) ≤ Real.log B := by
  apply Real.log_le_log (by exact_mod_cast radicalFrom_pos q n)
  have h : (radicalFrom q n:ℝ) ≤ (n:ℝ) := by exact_mod_cast radicalFrom_le q hn
  exact h.trans hb

/-- The positive absolute factor values for s ≥ 5. -/
def reducedCost (q s : ℕ) : ℝ :=
  6*Real.log (radicalFrom q (2*s^2-1)) + Real.log (radicalFrom q (s^2-1)) +
  4*Real.log (radicalFrom q (2*s^2-3)) + 2*Real.log (radicalFrom q (1+2*s^2))

/-- An explicit absolute constant, valid for any prime threshold. The first
factor's square removes multiplicities in the actual radical, not in a proxy
function supplied by hypothesis. -/
theorem pell_reducedCost_bound (q s t : ℕ) (hs : 5 ≤ s)
    (pell : t^2+1=2*s^2) :
    reducedCost q s ≤ 20*Real.log s + 6*Real.log 2 + 7*Real.log 3 := by
  have hs0 : 0<s := by omega
  have ht0 : t≠0 := by intro h;subst t;nlinarith
  have ht : t ≤ 2*s := by nlinarith
  have hsq : 2*s^2-1=t^2 := by omega
  have hsquare : 25 ≤ s^2 := by nlinarith
  have h1 : s^2-1≠0 := by omega
  have h2 : 2*s^2-3≠0 := by omega
  have h3 : 1+2*s^2≠0 := by omega
  have sp : 0<(s:ℝ) := by exact_mod_cast hs0
  have bt : (t:ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast ht
  have b1 : ((s^2-1:ℕ):ℝ) ≤ 3*(s:ℝ)^2 := by
    have : s^2-1 ≤ 3*s^2 := by omega
    exact_mod_cast this
  have b2 : ((2*s^2-3:ℕ):ℝ) ≤ 3*(s:ℝ)^2 := by
    have : 2*s^2-3 ≤ 3*s^2 := by omega
    exact_mod_cast this
  have b3 : ((1+2*s^2:ℕ):ℝ) ≤ 3*(s:ℝ)^2 := by
    have : 1+2*s^2 ≤ 3*s^2 := by nlinarith
    exact_mod_cast this
  have l0 := log_radical_le q ht0 bt
  have l1 := log_radical_le q h1 b1
  have l2 := log_radical_le q h2 b2
  have l3 := log_radical_le q h3 b3
  rw [Real.log_mul (by norm_num) sp.ne'] at l0
  rw [Real.log_mul (by norm_num) (pow_ne_zero 2 sp.ne'),Real.log_pow] at l1 l2 l3
  norm_num at l1 l2 l3
  unfold reducedCost
  rw [hsq,radicalFrom_square]
  linarith

end ArithCoh.Parshin.IterationThirtyOne
