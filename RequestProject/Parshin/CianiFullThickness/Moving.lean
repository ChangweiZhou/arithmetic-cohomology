module
public import RequestProject.Parshin.CianiSkeletalAudit.Denominator
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiFullThickness
open ArithCoh.Parshin.CianiSkeletalAudit

def movingCore (P Q : ℤ) : ℤ := 4*Q-3*P
def movingRoot (P Q : ℤ) : ℤ := Q-P
def movingJ (P Q : ℤ) : ℚ := Rat.divInt (64*(movingCore P Q)^3) (movingRoot P Q*P^2)

/-- A uniform cancellation cap, including the zero-numerator case. -/
theorem moving_gcd_cap (P Q : ℤ) (hcop : IsCoprime P Q) :
    Int.gcd (64*(movingCore P Q)^3) (movingRoot P Q*P^2) ∣ 4096 := by
  obtain ⟨x,y,hxy⟩ := hcop
  have hPB : IsCoprime P (movingRoot P Q) := by
    refine ⟨x+y,y,?_⟩
    unfold movingRoot
    linear_combination hxy
  have hMB : IsCoprime (movingCore P Q) (movingRoot P Q) := by
    obtain ⟨u,v,huv⟩ := hPB
    refine ⟨u,v-4*u,?_⟩
    unfold movingCore movingRoot at *
    linear_combination huv
  have hg4 : Int.gcd (movingCore P Q) P ∣ 4 := by
    have hM := Int.gcd_dvd_left (movingCore P Q) P
    have hP := Int.gcd_dvd_right (movingCore P Q) P
    have hQ : ((Int.gcd (movingCore P Q) P:ℕ):ℤ) ∣ 4*Q := by
      convert dvd_add hM (dvd_mul_of_dvd_right hP 3) using 1 <;> unfold movingCore <;> ring
    have h4 : ((Int.gcd (movingCore P Q) P:ℕ):ℤ) ∣ 4 := by
      have hsum := dvd_add (dvd_mul_of_dvd_right hP (4*x)) (dvd_mul_of_dvd_right hQ y)
      convert hsum using 1
      linear_combination -4*hxy
    exact_mod_cast h4
  let N := (64*(movingCore P Q)^3).natAbs
  let B := (movingRoot P Q).natAbs
  let p := P.natAbs
  have hB : Nat.gcd N B ∣ 64 := by
    have hgN := Int.gcd_dvd_left (64*(movingCore P Q)^3) (movingRoot P Q)
    have hgB := Int.gcd_dvd_right (64*(movingCore P Q)^3) (movingRoot P Q)
    have hc : IsCoprime ((Int.gcd (64*(movingCore P Q)^3) (movingRoot P Q):ℕ):ℤ)
        ((movingCore P Q)^3) := (hMB.symm.pow_right).of_isCoprime_of_dvd_left hgB
    exact_mod_cast hc.dvd_of_dvd_mul_right hgN
  have hp : Nat.gcd N (p^2) ∣ 4096 := by
    have hg := gcd_mul_dvd_mul_gcd (p^2) 64 ((movingCore P Q).natAbs^3)
    have h64 : Nat.gcd (p^2) 64 ∣ 64 := Nat.gcd_dvd_right _ _
    have hpow : Nat.gcd ((movingCore P Q).natAbs^3) (p^2) ∣ 64 := by
      have h := (power_gcd_bound (movingCore P Q).natAbs p).trans (pow_dvd_pow_of_dvd hg4 3)
      simpa [p, Int.gcd_def] using h
    have hmul := Nat.mul_dvd_mul h64 (by simpa [Nat.gcd_comm] using hpow)
    have hh := hg.trans hmul
    simpa [N, Int.natAbs_mul, Int.natAbs_pow, Nat.gcd_comm] using hh
  have hBp : B.Coprime (p^2) := by
    have h : Int.gcd (movingRoot P Q) (P^2) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hPB.symm.pow_right
    simpa [Int.gcd_def, Int.natAbs_pow, B,p] using h
  have hBB : Nat.gcd N B ∣ 4096 := hB.trans (by norm_num)
  have hc : (Nat.gcd N B).Coprime (Nat.gcd N (p^2)) :=
    hBp.of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hprod := hc.mul_dvd_of_dvd_of_dvd hBB hp
  have hh := (gcd_mul_dvd_mul_gcd N B (p^2)).trans hprod
  simpa [Int.gcd_def, Int.natAbs_mul, Int.natAbs_pow, N,B,p] using hh

/-- The actual reduced denominator and bounded power of two. -/
theorem moving_denominator (P Q : ℤ) (hcop : IsCoprime P Q)
    (hP : P ≠ 0) (hB : movingRoot P Q ≠ 0) :
    ∃ c : ℕ, c ≤ 12 ∧
      (movingRoot P Q).natAbs*P.natAbs^2 = (movingJ P Q).den*2^c := by
  have hcap := moving_gcd_cap P Q hcop
  change _ ∣ 2^12 at hcap
  obtain ⟨c,hc,hg⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 2)).mp hcap
  refine ⟨c,hc,?_⟩
  have hd : movingRoot P Q*P^2 ≠ 0 := mul_ne_zero hB (pow_ne_zero 2 hP)
  have heq : (movingJ P Q).den = ((movingRoot P Q).natAbs*P.natAbs^2)/2^c := by
    unfold movingJ
    rw [Rat.den_divInt, if_neg hd, Int.gcd_comm, hg]
    simp [Int.natAbs_mul, Int.natAbs_pow]
  rw [heq]
  apply (Nat.div_mul_cancel ?_).symm
  have hh := Int.gcd_dvd_right (64*(movingCore P Q)^3) (movingRoot P Q*P^2)
  have hdvd := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hh)
  simpa [Int.natAbs_mul, Int.natAbs_pow,hg] using hdvd
end ArithCoh.Parshin.CianiFullThickness
