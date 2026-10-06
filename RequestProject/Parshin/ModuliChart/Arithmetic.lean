module
public import RequestProject.Parshin.AllPrime.Normalized
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.ModEq
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.ModuliChart

/-- Common-value gcd includes zero entries. Only the whole list may not vanish. -/
def valueGcd {I : Type*} (s : Finset I) (v : I → ℤ) : ℕ := s.gcd (fun i => (v i).natAbs)

theorem valueGcd_positive {I : Type*} {s : Finset I} {v : I → ℤ}
    (hn : ∃ i ∈ s, v i ≠ 0) : 0 < valueGcd s v := by
  apply Nat.pos_of_ne_zero
  apply Finset.gcd_ne_zero_iff.mpr
  rcases hn with ⟨i,hi,hv⟩
  exact ⟨i,hi,by simpa using hv⟩

/-- Valuations of zero entries default to zero in Lean, so the correct
minimum statement is restricted to nonzero entries. The divisibility
formulation handles all entries uniformly. -/
theorem valueGcd_valuation {I : Type*} {s : Finset I} {v : I → ℤ}
    {p k : ℕ} (hp : p.Prime) (hn : ∃ i ∈ s, v i ≠ 0) :
    k ≤ padicValNat p (valueGcd s v) ↔ ∀ i ∈ s, p^k ∣ (v i).natAbs := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← padicValNat_dvd_iff_le (Nat.ne_of_gt (valueGcd_positive hn))]
  exact Finset.dvd_gcd_iff

theorem valueGcd_exact_order {I : Type*} {s : Finset I} {v : I → ℤ}
    {p k : ℕ} (hp : p.Prime) (hn : ∃ i ∈ s, v i ≠ 0)
    (hlo : ∀ i ∈ s, p^k ∣ (v i).natAbs)
    (hhi : ∃ i ∈ s, ¬ p^(k+1) ∣ (v i).natAbs) :
    padicValNat p (valueGcd s v) = k := by
  have hl := (valueGcd_valuation hp hn).mpr hlo
  have hh : ¬ k+1 ≤ padicValNat p (valueGcd s v) := by
    intro h
    have ht := (valueGcd_valuation hp hn).mp h
    rcases hhi with ⟨i,hi,h⟩
    exact h (ht i hi)
  omega

def selectedInt (a : Fin 7 → ℤ) : Fin 7 → ℤ :=
  ![a 4,a 2+a 4+a 6,a 0+2*a 4,a 1+a 4+a 5,a 2,a 1+a 2+a 3,a 1]

def recover {R : Type*} [CommRing R] (v : Fin 7 → R) : Fin 7 → R :=
  ![v 2-2*v 0,v 6,v 4,v 5-v 6-v 4,v 0,v 3-v 6-v 0,v 1-v 4-v 0]

theorem recover_selected (a : Fin 7 → ℤ) : recover (selectedInt a) = a := by
  ext i; fin_cases i <;> simp [recover,selectedInt,Matrix.cons_val_two] <;> ring

theorem common_divisor_coefficients (a : Fin 7 → ℤ) (d : ℤ) :
    (∀ i, d ∣ selectedInt a i) ↔ (∀ i, d ∣ a i) := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6
    simp [selectedInt,Matrix.cons_val_two] at h0 h1 h2 h3 h4 h5 h6
    intro i; fin_cases i
    · exact by
        have ht := dvd_sub h2 (dvd_mul_of_dvd_right h0 2)
        simpa using ht
    · exact h6
    · exact h4
    · exact by
        have ht := dvd_sub h5 (dvd_add h6 h4)
        simpa only [add_sub_cancel_left] using ht
    · exact h0
    · exact by
        have ht := dvd_sub h3 (dvd_add h6 h0)
        simpa only [add_sub_cancel_left] using ht
    · exact by
        have ht := dvd_sub h1 (dvd_add h4 h0)
        simpa only [add_sub_cancel_left] using ht
  · intro h i; fin_cases i <;> simp only [selectedInt,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    all_goals first | exact h _ | exact dvd_add (dvd_add (h _) (h _)) (h _) | exact dvd_add (h _) (dvd_mul_of_dvd_right (h _) 2)

theorem congruence_preserves_exact_order {p k a b : ℕ}
    (h : Nat.ModEq (p^(k+1)) a b) (hl : p^k ∣ a) (hh : ¬ p^(k+1) ∣ a) :
    p^k ∣ b ∧ ¬ p^(k+1) ∣ b := by
  constructor
  · exact (h.dvd_iff (pow_dvd_pow p (Nat.le_succ k))).mp hl
  · intro hb; exact hh ((h.dvd_iff dvd_rfl).mpr hb)

theorem valueGcd_constant {I : Type*} {s : Finset I} {v : I → ℤ} {g0 : ℕ}
    (hn : ∃ i ∈ s, v i ≠ 0) (hg0 : g0 ≠ 0)
    (horder : ∀ p : ℕ, p.Prime → padicValNat p (valueGcd s v) = padicValNat p g0) :
    valueGcd s v = g0 := by
  apply Nat.eq_of_factorization_eq (Nat.ne_of_gt (valueGcd_positive hn)) hg0
  intro p
  by_cases hp : p.Prime
  · simp only [Nat.factorization_def _ hp]
    exact horder p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

def selectedOver {R : Type*} [CommRing R] (a : Fin 7 → R) : Fin 7 → R :=
  ![a 4,a 2+a 4+a 6,a 0+2*a 4,a 1+a 4+a 5,a 2,a 1+a 2+a 3,a 1]

theorem recover_selected_over {R : Type*} [CommRing R] (a : Fin 7 → R) :
    recover (selectedOver a) = a := by
  ext i; fin_cases i <;> simp [recover,selectedOver,Matrix.cons_val_two] <;> ring

theorem selected_over_injective {R : Type*} [CommRing R] :
    Function.Injective (selectedOver (R := R)) := by
  intro a b h
  have he := congrArg recover h
  simpa only [recover_selected_over] using he
end ArithCoh.Parshin.ModuliChart
