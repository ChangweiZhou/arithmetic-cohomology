import RequestProject.Parshin.ModularPacketPowerStress.Budget
import RequestProject.Parshin.ModularPacketPowerStress.InertiaSpectrum
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.ModularPacketPowerStress.Ledger

/-- Residual cubic index and the additional odd-contact cost. -/
def cuspCost (n : ℕ) : ℚ :=
  (if n % 3=0 then 0 else 2/3)+
  (if n % 2=1 then (Nat.gcd 3 n:ℚ)/24 else 0)
def classCost : Fin 6 → ℚ := ![0,17/24,2/3,1/8,2/3,17/24]

theorem gcd_six (n : ℕ) : Nat.gcd 3 n=Nat.gcd 3 (n % 6) := by
  have h : n % 6 % 3=n % 3 := Nat.mod_mod_of_dvd n (by norm_num)
  rw [Nat.gcd_rec 3 n,Nat.gcd_rec 3 (n % 6),h]

/-- This proves the entire six-class table for every depth, rather than
only the first 120 depths in the supplied Python controls. -/
theorem universal_cusp_table (n : ℕ) : cuspCost n=classCost ⟨n % 6,Nat.mod_lt _ (by norm_num)⟩ := by
  have hm3 : n % 6 % 3=n % 3 := Nat.mod_mod_of_dvd n (by norm_num)
  have hm2 : n % 6 % 2=n % 2 := Nat.mod_mod_of_dvd n (by norm_num)
  have hg := gcd_six n
  have hh : ∀ j : Fin 6,
      (if j.val % 3=0 then (0:ℚ) else 2/3)+
      (if j.val % 2=1 then (Nat.gcd 3 j.val:ℚ)/24 else 0)=classCost j := by decide +kernel
  convert hh ⟨n % 6,Nat.mod_lt _ (by norm_num)⟩ using 1 <;>
    simp only [cuspCost,hm3,hm2,← hg]

theorem odd_cubic_quotient (n : ℕ) : (n/(Nat.gcd 3 n)) % 2=n % 2 := by
  have hg := Nat.gcd_dvd_right 3 n
  have hdiv : Nat.gcd 3 n ∣ 3 := Nat.gcd_dvd_left 3 n
  have hpos : 0<Nat.gcd 3 n := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have hb : Nat.gcd 3 n ≤ 3 := Nat.le_of_dvd (by norm_num) hdiv
  have hcases : Nat.gcd 3 n=1 ∨ Nat.gcd 3 n=3 := by
    exact (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdiv
  rcases hcases with h|h
  · simp [h]
  · have hh := Nat.div_mul_cancel hg
    rw [h] at hh ⊢
    omega

theorem residual_index_divides_three (n : ℕ) : 3/(Nat.gcd 3 n) ∣ 3 := by
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left 3 n)

theorem odd_quarter_cost (n : ℕ) :
    (1:ℚ)/(8*(3/(Nat.gcd 3 n):ℕ))=(Nat.gcd 3 n:ℚ)/24 := by
  have hd := Nat.gcd_dvd_left 3 n
  have hp : 0<Nat.gcd 3 n := Nat.gcd_pos_of_pos_left _ (by norm_num)
  have hb := Nat.le_of_dvd (by norm_num : 0<3) hd
  have hcases : Nat.gcd 3 n=1 ∨ Nat.gcd 3 n=3 := by
    exact (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd
  rcases hcases with h|h <;> norm_num [h]

theorem cube_blind_cost : cuspCost 3=1/8 ∧ (3:ℕ) % 3=0 := by decide +kernel

/-- Universal summation over all completions of an arbitrary relative
extension. This is the source of the extra half-mass different contribution. -/
theorem weighted_even_completion {P W : Type*} (s : Finset P)
    (above : P → Finset W) (weight : P → ℝ) (e f d : P → W → ℕ)
    (r : ℕ) (he : ∀ P ∈ s, ∀ w ∈ above P, 0<e P w ∧ Even (e P w))
    (hd : ∀ P ∈ s, ∀ w ∈ above P, e P w-1 ≤ d P w)
    (hdeg : ∀ P ∈ s, ∑ w ∈ above P, e P w*f P w=r)
    (hw : ∀ P ∈ s, 0 ≤ weight P) :
    (∑ P ∈ s, weight P)*(r:ℝ)/2 ≤
      ∑ P ∈ s, weight P*(∑ w ∈ above P, (f P w:ℝ)*(d P w:ℝ)) := by
  have hlocal : ∀ P ∈ s, weight P*(r:ℝ)/2 ≤
      weight P*(∑ w ∈ above P, (f P w:ℝ)*(d P w:ℝ)) := by
    intro P hP
    have hh := ArithCoh.Parshin.IntrinsicDescent.Ramification.even_completion_sum
      (above P) (e P) (f P) (d P) r (he P hP) (hd P hP) (hdeg P hP)
    nlinarith [mul_le_mul_of_nonneg_left hh (hw P hP)]
  simpa only [← Finset.sum_div,← Finset.sum_mul] using Finset.sum_le_sum hlocal
end ArithCoh.Parshin.ModularPacketPowerStress.Ledger
