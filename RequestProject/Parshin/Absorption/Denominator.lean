module
public import RequestProject.Parshin.Absorption.Arithmetic
public import RequestProject.Parshin.Absorption.Closing
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Absorption

def rationalInvariant (m n : ℤ) : ℚ := (numerator m n:ℚ)/(D m n:ℚ)^2

/-- The actual reduced rational denominator, with no cancellation certificate
or finite-place budget assumed. -/
theorem denominator_identity {m n : ℤ} (hprim : Int.gcd m n = 1) (hD : D m n ≠ 0) :
    ∃ c : ℕ, c ≤ 16 ∧ (rationalInvariant m n).den*2^c = (D m n).natAbs^2 := by
  obtain ⟨c,hc,hg⟩ := cancellation hprim
  refine ⟨c,hc,?_⟩
  have hsq : (D m n)^2 ≠ 0 := pow_ne_zero _ hD
  have hdiv : Int.gcd (numerator m n) ((D m n)^2) ∣ ((D m n)^2).natAbs := Nat.gcd_dvd_right _ _
  unfold rationalInvariant
  rw [← Int.cast_pow,← Rat.divInt_eq_div,Rat.den_mk,if_neg hsq]
  rw [← hg,Nat.div_mul_cancel hdiv,Int.natAbs_pow]

/-- Taking logs gives the exact arithmetic stable-discriminant correction.
Only its geometric identification with the elliptic stable discriminant is
needed later; the rational denominator itself is computed here. -/
theorem denominator_log {m n : ℤ} (hprim : Int.gcd m n = 1) (hD : D m n ≠ 0) :
    ∃ c : ℕ, c ≤ 16 ∧
      2*Real.log |(D m n:ℝ)| = Real.log ((rationalInvariant m n).den:ℝ)+(c:ℝ)*Real.log 2 := by
  obtain ⟨c,hc,he⟩ := denominator_identity hprim hD
  refine ⟨c,hc,?_⟩
  have hR : ((rationalInvariant m n).den:ℝ)*(2:ℝ)^c = |(D m n:ℝ)|^2 := by
    have hh : ((rationalInvariant m n).den:ℝ)*(2:ℝ)^c = ((D m n).natAbs:ℝ)^2 := by exact_mod_cast he
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hh
  have hd : (0:ℝ) < (rationalInvariant m n).den := by exact_mod_cast (rationalInvariant m n).den_pos
  have hE := congrArg Real.log hR
  rw [Real.log_mul hd.ne' (by positivity),Real.log_pow,Real.log_pow] at hE
  norm_num at hE
  simpa only [Real.log_abs] using hE.symm

theorem former_cost_absorbed {m n : ℤ} (hprim : Int.gcd m n = 1) (hD : D m n ≠ 0)
    {ΔE : Fin 3 → ℝ} {Δ0 : ℝ}
    (hstable : ΔE 0 = Real.log ((rationalInvariant m n).den:ℝ))
    (hpositive : ∀ i, 0 ≤ ΔE i) (hbudget : (∑ i, ΔE i) ≤ 2*Δ0) :
    Real.log |(Tangential.G m n:ℝ)| ≤ Δ0+8*Real.log 2 := by
  obtain ⟨c,hc,he⟩ := denominator_log hprim hD
  have hcR : (c:ℝ) ≤ 16 := by exact_mod_cast hc
  have hs : ΔE 0+ΔE 1+ΔE 2 ≤ 2*Δ0 := by simpa [Fin.sum_univ_succ,add_assoc] using hbudget
  have hcost : 2*Real.log |(Tangential.G m n:ℝ)| = ΔE 0+(c:ℝ)*Real.log 2 := by
    rw [hstable]; exact he
  exact cost_absorption hcost hcR (hpositive 1) (hpositive 2) hs
end ArithCoh.Parshin.Absorption
