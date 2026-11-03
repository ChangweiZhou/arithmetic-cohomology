import RequestProject.Parshin.FixedSExcess.Size

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.FixedSExcess
open CompactPlucker

/-- EXTERNAL INPUT, not a new axiom or a proof of Yu's theorem.
Rational-unit specialization of Yu 1999's fixed-prime logarithmic-form bound.
The constants depend on p, alpha and beta; no moving-prime uniformity is asserted. -/
def YuFixedPrimeInput : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (alpha beta : ℚ), alpha ≠ 0 → beta ≠ 0 →
    padicValRat p alpha=0 → padicValRat p beta=0 →
    ∃ C : ℝ, 0≤C ∧ ∀ N : ℕ, N ≠ 0 → alpha^N*beta-1 ≠ 0 →
      (padicValRat p (alpha^N*beta-1):ℝ)≤C*logarithmicScale N

lemma rational_unit (p n : ℕ) (hn : ¬p ∣ n) : padicValRat p (n:ℚ)=0 := by
  rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hn]
  norm_num

lemma normalized_integer_valuation (p n d : ℕ) (hp : p.Prime)
    (hn : n ≠ 0) (hd : d ≠ 0) (hunit : ¬p ∣ d) :
    padicValRat p (-(n:ℚ)/(d:ℚ))=(padicValNat p n:ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.div (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn))
    (Nat.cast_ne_zero.mpr hd)]
  simp only [padicValRat.neg,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hunit,
    Int.ofNat_zero,sub_zero]

/-- Instantiate only three fixed logarithmic forms, verifying the rational units
and exact conversion to the natural-number valuations. -/
theorem residual_bounds (yu : YuFixedPrimeInput) :
    ∃ C1 C2 C3 : ℝ, 0≤C1 ∧ 0≤C2 ∧ 0≤C3 ∧ ∀ N : ℕ, N ≠ 0 →
      (padicValNat 2 (3*5^N+1):ℝ)≤C1*logarithmicScale N ∧
      (padicValNat 2 (5*5^N+3):ℝ)≤C2*logarithmicScale N ∧
      (padicValNat 3 (2*5^N+1):ℝ)≤C3*logarithmicScale N := by
  have h25 : padicValRat 2 (5:ℚ)=0 := rational_unit 2 5 (by decide)
  have h23 : padicValRat 2 (3:ℚ)=0 := rational_unit 2 3 (by decide)
  have h35 : padicValRat 3 (5:ℚ)=0 := rational_unit 3 5 (by decide)
  have h32 : padicValRat 3 (2:ℚ)=0 := rational_unit 3 2 (by decide)
  have hb1 : padicValRat 2 (-3:ℚ)=0 := by simpa only [padicValRat.neg] using h23
  have hb2 : padicValRat 2 (-5/3:ℚ)=0 := by
    letI : Fact (Nat.Prime 2) := ⟨by decide⟩
    rw [padicValRat.div (by norm_num) (by norm_num),padicValRat.neg,h25,h23]
    norm_num
  have hb3 : padicValRat 3 (-2:ℚ)=0 := by simpa only [padicValRat.neg] using h32
  obtain ⟨C1,hC1,h1⟩ := yu 2 (by decide) 5 (-3) (by norm_num) (by norm_num) h25 hb1
  obtain ⟨C2,hC2,h2⟩ := yu 2 (by decide) 5 (-5/3) (by norm_num) (by norm_num) h25 hb2
  obtain ⟨C3,hC3,h3⟩ := yu 3 (by decide) 5 (-2) (by norm_num) (by norm_num) h35 hb3
  refine ⟨C1,C2,C3,hC1,hC2,hC3,?_⟩
  intro N hN
  have he1 : (5:ℚ)^N*(-3)-1=-((3*5^N+1:ℕ):ℚ)/1 := by push_cast; ring
  have he2 : (5:ℚ)^N*(-5/3)-1=-((5*5^N+3:ℕ):ℚ)/3 := by push_cast; ring
  have he3 : (5:ℚ)^N*(-2)-1=-((2*5^N+1:ℕ):ℚ)/1 := by push_cast; ring
  have hn1 : 3*5^N+1 ≠ 0 := by omega
  have hn2 : 5*5^N+3 ≠ 0 := by omega
  have hn3 : 2*5^N+1 ≠ 0 := by omega
  have hz1 : (5:ℚ)^N*(-3)-1 ≠ 0 := by
    rw [he1]; exact div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn1)) (by norm_num)
  have hz2 : (5:ℚ)^N*(-5/3)-1 ≠ 0 := by
    rw [he2]; exact div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn2)) (by norm_num)
  have hz3 : (5:ℚ)^N*(-2)-1 ≠ 0 := by
    rw [he3]; exact div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn3)) (by norm_num)
  have hv1 : padicValRat 2 ((5:ℚ)^N*(-3)-1)=(padicValNat 2 (3*5^N+1):ℤ) := by
    rw [he1]; exact normalized_integer_valuation 2 _ 1 (by decide) hn1 (by decide) (by decide)
  have hv2 : padicValRat 2 ((5:ℚ)^N*(-5/3)-1)=(padicValNat 2 (5*5^N+3):ℤ) := by
    rw [he2]; exact normalized_integer_valuation 2 _ 3 (by decide) hn2 (by decide) (by decide)
  have hv3 : padicValRat 3 ((5:ℚ)^N*(-2)-1)=(padicValNat 3 (2*5^N+1):ℤ) := by
    rw [he3]; exact normalized_integer_valuation 3 _ 1 (by decide) hn3 (by decide) (by decide)
  have hh1 := h1 N hN hz1
  have hh2 := h2 N hN hz2
  have hh3 := h3 N hN hz3
  simp only [hv1,hv2,hv3,Int.cast_natCast] at hh1 hh2 hh3
  exact ⟨hh1,hh2,hh3⟩

end ArithCoh.Parshin.FixedSExcess
