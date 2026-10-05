module
public import RequestProject.Parshin.K4Pencil.Finite
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.K4Pencil

def badPrimes : Finset ℕ := B.natAbs.primeFactors

theorem badPrimes_prime {p : ℕ} (hp : p ∈ badPrimes) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

theorem badPrimes_divides {p : ℕ} (hp : p ∈ badPrimes) : (p:ℤ) ∣ B := by
  exact Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp)

theorem two_mem_badPrimes : 2 ∈ badPrimes := by
  norm_num [badPrimes,Nat.mem_primeFactors,B,T₀,R₀]

theorem three_mem_badPrimes : 3 ∈ badPrimes := by
  norm_num [badPrimes,Nat.mem_primeFactors,B,T₀,R₀]

theorem badPrimes_exceptionalCost {n : ℤ} (hn : M ∣ n) :
    exceptionalCost badPrimes n = 46*Real.log 2+8*Real.log 3 := by
  exact exceptionalCost_congruence (fun _ hp => badPrimes_prime hp)
    (fun _ hp => badPrimes_divides hp) two_mem_badPrimes three_mem_badPrimes hn
end ArithCoh.Parshin.K4Pencil
