module
public import RequestProject.Parshin.AllPrime.Vertical
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Factorization.Basic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.AllPrime

theorem local_normalized_bound {W : Type*} (s : Finset W)
    {e f δ : W → ℝ} {ν c d : ℝ}
    (hd : 0 < d) (hc : 0 ≤ c) (hf : ∀ w ∈ s, 0 ≤ f w)
    (hdegree : ∑ w ∈ s, e w*f w = d)
    (hlocal : ∀ w ∈ s, |δ w-e w*ν| ≤ c*e w) :
    |(∑ w ∈ s, δ w*f w)/d-ν| ≤ c := by
  have hlo : ∀ w ∈ s, -c*(e w*f w) ≤ δ w*f w-ν*(e w*f w) := by
    intro w hw
    have h := (abs_le.mp (hlocal w hw)).1
    have hm := mul_le_mul_of_nonneg_right h (hf w hw)
    nlinarith
  have hhi : ∀ w ∈ s, δ w*f w-ν*(e w*f w) ≤ c*(e w*f w) := by
    intro w hw
    have h := (abs_le.mp (hlocal w hw)).2
    have hm := mul_le_mul_of_nonneg_right h (hf w hw)
    nlinarith
  have hl := Finset.sum_le_sum hlo
  have hh := Finset.sum_le_sum hhi
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,hdegree] at hl hh
  apply abs_le.mpr
  constructor
  · have ht : -c+ν ≤ (∑ w ∈ s, δ w*f w)/d := by
      apply (le_div_iff₀ hd).mpr
      nlinarith
    linarith
  · have ht : (∑ w ∈ s, δ w*f w)/d ≤ c+ν := by
      apply (div_le_iff₀ hd).mpr
      nlinarith
    linarith

theorem natAbs_real (N : ℤ) : (N.natAbs:ℝ) = |(N:ℝ)| := by
  rw [Nat.cast_natAbs,Int.cast_abs]

theorem log_valuation_sum {N : ℤ} (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hcontains : N.natAbs.primeFactors ⊆ P) :
    Real.log |(N:ℝ)| = ∑ p ∈ P, (padicValInt p N:ℝ)*Real.log p := by
  rw [← natAbs_real,Real.log_nat_eq_sum_factorization]
  unfold Finsupp.sum
  have ht : N.natAbs.factorization.support ⊆ P := hcontains
  rw [Finset.sum_subset ht]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.factorization_def _ (hprime p hp)]
    rfl
  · intro p hp hnot
    simp only [Finsupp.notMem_support_iff.mp hnot,Nat.cast_zero,zero_mul]

/-- Ramification and residue-degree weights cancel the extension degree.
The local discrepancy, not the polynomial valuation, is bounded. -/
theorem normalized_comparison {W : Type*} (P : Finset ℕ) (places : ℕ → Finset W)
    {e f δ : ℕ → W → ℝ} {c : ℕ → ℝ} {d Δ : ℝ} {N : ℤ}
    (hd : 0 < d) (hc : ∀ p ∈ P, 0 ≤ c p)
    (hf : ∀ p ∈ P, ∀ w ∈ places p, 0 ≤ f p w)
    (hprime : ∀ p ∈ P, p.Prime) (hcontains : N.natAbs.primeFactors ⊆ P)
    (hdegree : ∀ p ∈ P, ∑ w ∈ places p, e p w*f p w = d)
    (hlocal : ∀ p ∈ P, ∀ w ∈ places p,
      |δ p w-e p w*(padicValInt p N:ℝ)| ≤ c p*e p w)
    (hΔ : Δ = ∑ p ∈ P, ((∑ w ∈ places p, δ p w*f p w)/d)*Real.log p) :
    |Δ-Real.log (|(N:ℝ)|)| ≤ ∑ p ∈ P, c p*Real.log p := by
  have hp (p : ℕ) (hp : p ∈ P) :=
    local_normalized_bound (places p) hd (hc p hp) (hf p hp) (hdegree p hp) (hlocal p hp)
  have hlog (p : ℕ) (hp : p ∈ P) : 0 ≤ Real.log (p:ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (hprime p hp).one_le
  have hlo : ∀ p ∈ P,
      -(c p*Real.log p) ≤ ((∑ w ∈ places p,δ p w*f p w)/d-(padicValInt p N:ℝ))*Real.log p := by
    intro p hmem
    have h := mul_le_mul_of_nonneg_right (abs_le.mp (hp p hmem)).1 (hlog p hmem)
    nlinarith
  have hhi : ∀ p ∈ P,
      ((∑ w ∈ places p,δ p w*f p w)/d-(padicValInt p N:ℝ))*Real.log p ≤ c p*Real.log p := by
    intro p hmem
    exact mul_le_mul_of_nonneg_right (abs_le.mp (hp p hmem)).2 (hlog p hmem)
  have hl := Finset.sum_le_sum hlo
  have hh := Finset.sum_le_sum hhi
  simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib] at hl hh
  rw [← log_valuation_sum P hprime hcontains,← hΔ] at hl hh
  exact abs_le.mpr ⟨hl,hh⟩
end ArithCoh.Parshin.AllPrime
