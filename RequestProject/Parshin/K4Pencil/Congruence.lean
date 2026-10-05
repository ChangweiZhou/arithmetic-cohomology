module
public import RequestProject.Parshin.K4Pencil.Growth
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.K4Pencil

def T₀ : ℤ := 43*53*14593*2450779*185142479719
def R₀ : ℤ := 8594249235424298607373
def B : ℤ := 30*359*727*T₀*R₀
def M : ℤ := 2^46*3^8*B

theorem modulus_value : M = 468820971845333835183315384269731609781536625772172013372547640810536960 := by
  norm_num [M,B,T₀,R₀]

theorem valuation_stable {p : ℕ} [Fact p.Prime] {v c : ℤ}
    (hc : c ≠ 0) (hd : (p:ℤ)^(padicValInt p c+1) ∣ v-c) :
    v ≠ 0 ∧ padicValInt p v = padicValInt p c := by
  have hn : ¬ (p:ℤ)^(padicValInt p c+1) ∣ c := by
    rw [padicValInt_dvd_iff]
    simp [hc]
  have hv : v ≠ 0 := by
    intro h
    rw [h,zero_sub] at hd
    exact hn (dvd_neg.mp hd)
  have hlo : (p:ℤ)^padicValInt p c ∣ v := by
    have hsmall : (p:ℤ)^padicValInt p c ∣ (p:ℤ)^(padicValInt p c+1) :=
      pow_dvd_pow _ (by omega)
    have h := dvd_add (hsmall.trans hd) (padicValInt_dvd c)
    simpa using h
  have hhi : ¬ (p:ℤ)^(padicValInt p c+1) ∣ v := by
    intro h
    have hsub := dvd_sub h hd
    have heq : v-(v-c) = c := by ring
    rw [heq] at hsub
    exact hn hsub
  rw [padicValInt_dvd_iff] at hlo hhi
  exact ⟨hv, by rcases hlo with h | h; contradiction; omega⟩

theorem D_congruence_valuation {p : ℕ} [Fact p.Prime] {n : ℤ}
    (hp : (p:ℤ) ∣ B) (hn : M ∣ n) :
    D n ≠ 0 ∧ padicValInt p (D n) = padicValInt p (D (0:ℤ)) := by
  have hc : D (0:ℤ) ≠ 0 := by rw [D_zero]; norm_num
  have hm : (p:ℤ)^(padicValInt p (D (0:ℤ))+1) ∣ M := by
    have h := mul_dvd_mul (padicValInt_dvd (p := p) (D (0:ℤ))) hp
    rw [← pow_succ] at h
    rw [D_zero] at h
    simpa [M] using (dvd_neg.mpr h)
  have hd : n ∣ D n-D (0:ℤ) := by rw [D_difference]; exact dvd_mul_right _ _
  exact valuation_stable hc (hm.trans (hn.trans hd))

theorem D_zero_valuation {p : ℕ} [Fact p.Prime] :
    padicValInt p (D (0:ℤ)) = if p = 2 then 46 else if p = 3 then 8 else 0 := by
  rw [D_zero]
  have he : (-(2^46*3^8):ℤ).natAbs = (2:ℕ)^46*3^8 := by norm_num
  change padicValNat p (-(2^46*3^8):ℤ).natAbs = _
  rw [he]
  split_ifs with h₂ h₃
  · subst p
    exact padicValNat_mul_pow_left 46 8 (by decide)
  · subst p
    exact padicValNat_mul_pow_right 46 8 (by decide)
  · rw [padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_prime_prime_pow 46 h₂, padicValNat_prime_prime_pow 8 h₃]

def exceptionalCost (S : Finset ℕ) (n : ℤ) : ℝ :=
  ∑ p ∈ S, (padicValInt p (D n):ℝ)*Real.log p

theorem exceptionalCost_congruence {S : Finset ℕ} {n : ℤ}
    (hprime : ∀ p ∈ S, p.Prime) (hdiv : ∀ p ∈ S, (p:ℤ) ∣ B)
    (h₂ : 2 ∈ S) (h₃ : 3 ∈ S) (hn : M ∣ n) :
    exceptionalCost S n = 46*Real.log 2+8*Real.log 3 := by
  unfold exceptionalCost
  have he : ∀ p ∈ S, (padicValInt p (D n):ℝ)*Real.log p =
      (if p = 2 then 46*Real.log 2 else 0)+(if p = 3 then 8*Real.log 3 else 0) := by
    intro p hp
    letI : Fact p.Prime := ⟨hprime p hp⟩
    rw [(D_congruence_valuation (hdiv p hp) hn).2, D_zero_valuation]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib]
  simp [h₂,h₃]
end ArithCoh.Parshin.K4Pencil
