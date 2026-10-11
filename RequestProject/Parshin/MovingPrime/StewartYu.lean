import RequestProject.Parshin.MovingPrime.Triples
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.MovingPrime

def abcRadical (x y z:ℕ) : ℕ := ∏ p ∈ (x*y*z).primeFactors, p
def greatestPrime (n:ℕ) : ℕ := max 1 (n.primeFactors.sup id)
def smallPrime (x y z:ℕ) : ℕ := min (greatestPrime x) (min (greatestPrime y) (greatestPrime z))
def yuExponent (C G:ℝ) : ℝ := C*Real.log (Real.log (Real.log (max G 16)))/Real.log (Real.log G)

/-- Published external arithmetic input (Stewart–Yu, Duke Math. J. 108 (2001),
Theorem 2). This definition is a proposition, not a declared axiom. -/
def StewartYuInput (C:ℝ) : Prop := ∀ x y z:ℕ,
  0<x → 0<y → x+y=z → Nat.Coprime x y → 2<z →
  Real.log (z:ℝ) < (smallPrime x y z:ℝ)*
    (abcRadical x y z:ℝ)^yuExponent C (abcRadical x y z:ℝ)

lemma triple_small_prime (N:ℕ) (i:Fin 4) :
    smallPrime (tripleX N i) (tripleY i) (tripleZ N i) ≤ 3 := by
  have hh : greatestPrime (tripleY i) ≤ 3 := by
    have hy : tripleY i ≤ 3 := by fin_cases i <;> norm_num [tripleY]
    unfold greatestPrime
    apply max_le (by decide)
    apply Finset.sup_le
    intro p hp
    exact (Nat.le_of_mem_primeFactors hp).trans hy
  exact (le_trans (min_le_right _ _) (min_le_left _ _)).trans hh

/-- All positivity, coprimality and small-prime hypotheses are produced for the
four actual sequences. The published theorem remains the explicit parameter. -/
theorem specialized_stewartYu (C:ℝ) (hSY:StewartYuInput C)
    (N:ℕ) (hN:N ≠ 0) (i:Fin 4) :
    Real.log (tripleZ N i:ℝ) < 3*
      (abcRadical (tripleX N i) (tripleY i) (tripleZ N i):ℝ)^
        yuExponent C (abcRadical (tripleX N i) (tripleY i) (tripleZ N i):ℝ) := by
  obtain ⟨hx,hy,he,hcop⟩ := primitive_triples N hN i
  have hz : 2<tripleZ N i := by
    have hp : 1<5^N := one_lt_pow₀ (by decide) hN
    have hp5 : 5≤5^N := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
      rw [pow_succ]
      have : 0<5^n := pow_pos (by decide) _
      omega
    fin_cases i <;> simp [tripleZ,pow_succ] <;> omega
  apply (hSY _ _ _ hx hy he hcop hz).trans_le
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast triple_small_prime N i
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
end ArithCoh.Parshin.MovingPrime
