module
public import RequestProject.Parshin.Absorption.Denominator
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Absorption

/-- Reduction to the actual reduced denominator works at every prime,
including two. Tate/stable reduction identifies this algebraic pole length
with the geometric elliptic circle length. -/
theorem rational_pole_length (q : ℚ) {p : ℕ} (hp : p.Prime) :
    max 0 (-padicValRat p q) = (padicValNat p q.den:ℤ) := by
  by_cases hd : p ∣ q.den
  · have hnum : ¬ (p:ℤ) ∣ q.num := by
      intro hn
      have hnN : p ∣ q.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hn
      have hg := Nat.dvd_gcd hnN hd
      rw [q.reduced.gcd_eq_one] at hg
      exact hp.not_dvd_one hg
    rw [padicValRat,padicValInt.eq_zero_of_not_dvd hnum]
    simp
  · rw [padicValRat,padicValNat.eq_zero_of_not_dvd hd]
    simp only [Nat.cast_zero,sub_zero]
    exact max_eq_left (by omega)

/-- Stable Tate lengths over a common extension normalize to the actual
rational j-denominator. Only the local geometric Tate identification is an
input; the prime sum and extension-degree cancellation are deductions. -/
theorem stable_denominator {W : Type*} (q : ℚ) (P : Finset ℕ) (places : ℕ → Finset W)
    (ram residue ell : ℕ → W → ℝ) {degree : ℝ}
    (hd : 0 < degree) (hprime : ∀ p ∈ P, p.Prime)
    (hcoverage : q.den.primeFactors ⊆ P)
    (hdegree : ∀ p ∈ P, ∑ w ∈ places p, ram p w*residue p w = degree)
    (hTate : ∀ p ∈ P, ∀ w ∈ places p,
      ell p w = ram p w*(max 0 (-padicValRat p q):ℝ)) :
    ArithCoh.Parshin.Horikawa.finiteMass P places residue ell degree = Real.log (q.den:ℝ) := by
  open ArithCoh.Parshin.Horikawa ArithCoh.Parshin.AllPrime in
  have hmass : finiteMass P places residue ell degree = ∑ p ∈ P, (padicValInt p (q.den:ℤ):ℝ)*Real.log p := by
    unfold finiteMass
    apply Finset.sum_congr rfl
    intro p hp
    have hs : (∑ w ∈ places p, ell p w*residue p w) = degree*(padicValNat p q.den:ℝ) := by
      calc _ = ∑ w ∈ places p, (ram p w*residue p w)*(padicValNat p q.den:ℝ) := by
             apply Finset.sum_congr rfl
             intro w hw
             have hpole : max (0:ℝ) (-(padicValRat p q:ℝ)) = (padicValNat p q.den:ℝ) := by
               have hh := congrArg (fun z : ℤ => (z:ℝ)) (rational_pole_length q (hprime p hp))
               simpa only [Int.cast_max,Int.cast_zero,Int.cast_neg,Int.cast_natCast] using hh
             rw [hTate p hp w hw,hpole]
             ring
           _ = degree*(padicValNat p q.den:ℝ) := by rw [← Finset.sum_mul,hdegree p hp]
    rw [hs]
    have hval : padicValInt p (q.den:ℤ) = padicValNat p q.den := padicValInt.of_nat
    rw [hval]
    field_simp
  have hl := ArithCoh.Parshin.AllPrime.log_valuation_sum P hprime (N := (q.den:ℤ))
    (by simpa using hcoverage)
  rw [hmass,← hl]
  simp

end ArithCoh.Parshin.Absorption
