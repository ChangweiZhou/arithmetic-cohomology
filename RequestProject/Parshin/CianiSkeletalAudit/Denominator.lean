module
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiSkeletalAudit

/-- Bezout transfers divisibility across coprime factors without prime sampling. -/
theorem transfer_common_divisor (d A n c B : ℤ) (hcop : IsCoprime A n)
    (hA : d ∣ c*A) (hB : d ∣ n*B) : d ∣ c*B := by
  obtain ⟨x,y,hxy⟩ := hcop
  have hx := dvd_mul_of_dvd_left hA (x*B)
  have hy := dvd_mul_of_dvd_left hB (y*c)
  have hs := dvd_add hx hy
  convert hs using 1
  linear_combination -c*B*hxy

theorem power_gcd_bound (A B : ℕ) :
    Nat.gcd (A^3) (B^2) ∣ (Nat.gcd A B)^3 := by
  have hb : B^2 ∣ B^3 := pow_dvd_pow B (by norm_num)
  have h : Nat.gcd (A^3) (B^2) ∣ Nat.gcd (A^3) (B^3) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hb)
  rwa [Nat.pow_gcd_pow] at h

/-- The sharp 2^16 cancellation ceiling follows from primitive coprimality. -/
theorem cancellation_bound_aux (A B n : ℕ)
    (hAn : A.Coprime n) (hAB : Nat.gcd A B ∣ 16) :
    Nat.gcd (16*A^3) (n^2*B^2) ∣ 65536 := by
  let d := Nat.gcd (16*A^3) (n^2*B^2)
  have hA : (d:ℤ) ∣ (16:ℤ)*(A:ℤ)^3 := by exact_mod_cast Nat.gcd_dvd_left _ _
  have hB : (d:ℤ) ∣ (n:ℤ)^2*(B:ℤ)^2 := by exact_mod_cast Nat.gcd_dvd_right _ _
  have hcop : IsCoprime ((A:ℤ)^3) ((n:ℤ)^2) := hAn.isCoprime.pow
  have hB' : d ∣ 16*B^2 := by
    exact_mod_cast transfer_common_divisor d ((A:ℤ)^3) ((n:ℤ)^2) 16 ((B:ℤ)^2) hcop hA hB
  have hg : d ∣ Nat.gcd (16*A^3) (16*B^2) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hB'
  rw [Nat.gcd_mul_left] at hg
  have hp : Nat.gcd (A^3) (B^2) ∣ 16^3 :=
    (power_gcd_bound A B).trans (pow_dvd_pow_of_dvd hAB 3)
  exact hg.trans (by convert Nat.mul_dvd_mul_left 16 hp using 1 <;> norm_num)

/-- Actual integer numerator/denominator gcd for every primitive pair,
including signed m and residue characteristic two. -/
theorem primitive_cancellation_bound (m n : ℤ) (hcop : IsCoprime m n) :
    Int.gcd (16*(m^2+12*n^2)^3) ((n*(m^2-4*n^2))^2) ∣ 65536 := by
  let A := m^2+12*n^2
  let B := m^2-4*n^2
  have hm : IsCoprime (m^2) n := hcop.pow_left
  obtain ⟨x,y,hxy⟩ := hm
  have hAn : IsCoprime A n := by
    refine ⟨x,y-12*x*n,?_⟩
    dsimp [A]
    linear_combination hxy
  have hgA : ((Int.gcd A B : ℕ):ℤ) ∣ A := Int.gcd_dvd_left A B
  have hgB : ((Int.gcd A B : ℕ):ℤ) ∣ B := Int.gcd_dvd_right A B
  have hg16n : ((Int.gcd A B : ℕ):ℤ) ∣ 16*n^2 := by
    convert dvd_sub hgA hgB using 1 <;> dsimp [A,B] <;> ring
  have hgn : IsCoprime ((Int.gcd A B : ℕ):ℤ) n :=
    hAn.of_isCoprime_of_dvd_left hgA
  have hg16 : Int.gcd A B ∣ 16 := by
    exact_mod_cast hgn.pow_right.dvd_of_dvd_mul_right hg16n
  have hAnNat : A.natAbs.Coprime n.natAbs :=
    (Int.isCoprime_iff_gcd_eq_one.mp hAn)
  have h := cancellation_bound_aux A.natAbs B.natAbs n.natAbs hAnNat hg16
  simpa [Int.gcd_def, Int.natAbs_mul, Int.natAbs_pow, A, B, mul_pow] using h

/-- Hence no odd prime can cancel, and the gcd is a bounded power of two. -/
theorem primitive_cancellation_power_two (m n : ℤ) (hcop : IsCoprime m n) :
    ∃ c : ℕ, c ≤ 16 ∧
      Int.gcd (16*(m^2+12*n^2)^3) ((n*(m^2-4*n^2))^2) = 2^c := by
  have h := primitive_cancellation_bound m n hcop
  change _ ∣ 2^16 at h
  exact (Nat.dvd_prime_pow (by norm_num : Nat.Prime 2)).mp h
end ArithCoh.Parshin.CianiSkeletalAudit
