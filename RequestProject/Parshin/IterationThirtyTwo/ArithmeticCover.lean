import RequestProject.Parshin.IterationThirtyTwo.ExtremalPolynomial
import RequestProject.Parshin.IterationThirtyOne.Radical

/-! An integral representative of the same cover, obtained by scaling both
coordinates together. Its norm is an actual integer identity. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace ArithCoh.Parshin.IterationThirtyTwo
open ArithCoh.Parshin.IterationThirtyOne

def integralA (d : ℕ) (m : ℤ) : ℤ := (coverU (2:ℤ) d).eval (2*m)
def integralB (d : ℕ) (m : ℤ) : ℤ := 2*(coverV (2:ℤ) d).eval (2*m)

theorem integral_cover_norm (d : ℕ) (m : ℤ) :
    (integralB d m)^2-2*(integralA d m)^2 =
      -(2^(d+1))*(2*m^2-1)^d := by
  have h := congrArg (Polynomial.eval (2*m)) (cover_norm (2:ℤ) d)
  simp only [eval_sub,eval_pow,eval_mul,eval_C,eval_X] at h
  have he : (2*m)^2-2=2*(2*m^2-1) := by ring
  rw [he,mul_pow] at h
  simp only [integralA,integralB,pow_succ]
  linear_combination -2*h

/-- Removing powers and a power of two really preserves the filtered prime
set. No squarefree-radical lower bound is inferred from this identity. -/
theorem radical_twopower_power {q n d e : ℕ} (hq : 2<q)
    (hn : n≠0) (hd : d≠0) (he : e≠0) :
    radicalFrom q (2^e*n^d)=radicalFrom q n := by
  unfold radicalFrom
  rw [Nat.primeFactors_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hn),
      Nat.primeFactors_pow 2 he,Nat.primeFactors_pow n hd]
  have hf : ((2:ℕ).primeFactors.filter (fun p => q≤p))=∅ := by
    simp [Nat.prime_two.primeFactors]
    exact hq
  rw [Finset.filter_union,hf,Finset.empty_union]

/-- Actual prime radical of the evaluated integer norm, for every cover degree. -/
theorem integral_cover_radical {q d : ℕ} (hq : 2<q) (hd : d≠0)
    (m : ℤ) (hm : 2*m^2-1≠0) :
    radicalFrom q (((integralB d m)^2-2*(integralA d m)^2).natAbs)=
      radicalFrom q ((2*m^2-1).natAbs) := by
  rw [integral_cover_norm]
  simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_pow]
  change radicalFrom q (2^(d+1)*(2*m^2-1).natAbs^d)=_
  apply radical_twopower_power hq _ hd (by omega)
  exact Int.natAbs_ne_zero.mpr hm

end ArithCoh.Parshin.IterationThirtyTwo
