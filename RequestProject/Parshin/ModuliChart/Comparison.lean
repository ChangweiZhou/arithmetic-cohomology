module
public import RequestProject.Parshin.AllPrime.Normalized
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.ModuliChart
open ArithCoh.Parshin.AllPrime

/-- Coefficient control includes horizontal exceptional components. Positive
multiplicity in E is needed only where a horizontal coefficient is nonzero. -/
theorem horizontal_coefficient_bound {I : Type*} [DecidableEq I]
    (a : I →₀ ℤ) (horizontal : I → Prop) [DecidablePred horizontal]
    (m : I → ℤ) (hm : ∀ i, 0 ≤ m i)
    (hs : ∀ i, horizontal i → a i ≠ 0 → 0 < m i) :
    ∃ c : ℕ, ∀ i, horizontal i → |a i| ≤ (c:ℤ)*m i := by
  let c := ∑ i ∈ a.support, (a i).natAbs
  refine ⟨c,?_⟩
  intro i hi
  by_cases ha : a i = 0
  · simp only [ha,abs_zero]; exact mul_nonneg (by positivity) (hm i)
  · have hmem : i ∈ a.support := Finsupp.mem_support_iff.mpr ha
    have hc : (a i).natAbs ≤ c := Finset.single_le_sum (f := fun j => (a j).natAbs) (fun _ _ => Nat.zero_le _) hmem
    have hc' : |a i| ≤ (c:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hc
    have hmi := hs i hi ha
    have hc0 : (0:ℤ) ≤ c := by positivity
    nlinarith

/-- Construct a single horizontal coefficient and the finite vertical
fiber cost from the finitely supported discrepancy. -/
theorem mixed_coefficient_domination {I : Type*} [DecidableEq I]
    (a : I →₀ ℤ) (horizontal : I → Prop) [DecidablePred horizontal]
    (prime : I → ℕ) (mE mV : I → ℤ)
    (hE : ∀ i, 0 ≤ mE i)
    (hH : ∀ i, horizontal i → a i ≠ 0 → 0 < mE i)
    (hV : ∀ i, ¬ horizontal i → 0 < mV i) :
    ∃ c : ℕ, ∀ i, |a i| ≤ (c:ℤ)*mE i+
      (if horizontal i then 0 else (fiberCost a prime (prime i):ℤ)*mV i) := by
  obtain ⟨c,hc⟩ := horizontal_coefficient_bound a horizontal mE hE hH
  refine ⟨c,?_⟩
  intro i
  by_cases hi : horizontal i
  · simp only [hi,ite_true,add_zero]; exact hc i hi
  · simp only [hi,ite_false]
    have hv := coefficient_domination a prime i (hV i hi)
    have he := mul_nonneg (by positivity : (0:ℤ) ≤ c) (hE i)
    exact hv.trans (by linarith)

/-- Normal Cartier effectivity turns the coefficient bound into both divisor
inequalities, before any trait order or arithmetic comparison is used. -/
theorem cartier_domination {I D : Type*} [AddCommGroup D] [PartialOrder D]
    (ord : I → D →+ ℤ) (W E V : D) (c : ℕ)
    (hcoeff : ∀ i, |ord i W| ≤ (c:ℤ)*ord i E+ord i V)
    (hnormal : ∀ d : D, (∀ i, 0 ≤ ord i d) → 0 ≤ d) :
    0 ≤ c • E+V+W ∧ 0 ≤ c • E+V-W := by
  constructor <;> apply hnormal <;> intro i
  · simp only [map_add,map_nsmul,nsmul_eq_mul]
    have h := hcoeff i; linarith [neg_abs_le (ord i W)]
  · simp only [map_sub,map_add,map_nsmul,nsmul_eq_mul]
    have h := hcoeff i; linarith [le_abs_self (ord i W)]

theorem exceptional_trait {D : Type*} [AddCommGroup D] [PartialOrder D]
    {W E V : D} {c : ℕ} (pull : D →+ ℤ)
    (hpositive : ∀ d, 0 ≤ d → 0 ≤ pull d)
    (hdom : 0 ≤ c • E+V+W ∧ 0 ≤ c • E+V-W)
    {ram ν b : ℤ} (hE : pull E = ram*ν) (hV : pull V = ram*b) :
    |pull W| ≤ ((c:ℤ)*ν+b)*ram := by
  have h1 := hpositive _ hdom.1; have h2 := hpositive _ hdom.2
  simp only [map_add,map_sub,map_nsmul,nsmul_eq_mul,hE,hV] at h1 h2
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem horizontal_normalized_comparison {W : Type*} (P : Finset ℕ) (places : ℕ → Finset W)
    {e f δ : ℕ → W → ℝ} {b : ℕ → ℝ} {c d Δ : ℝ} {N g : ℤ}
    (hd : 0 < d) (hc : 0 ≤ c) (hb : ∀ p ∈ P, 0 ≤ b p)
    (hf : ∀ p ∈ P, ∀ w ∈ places p, 0 ≤ f p w)
    (hprime : ∀ p ∈ P, p.Prime)
    (hN : N.natAbs.primeFactors ⊆ P) (hg : g.natAbs.primeFactors ⊆ P)
    (hdegree : ∀ p ∈ P, ∑ w ∈ places p, e p w*f p w = d)
    (hlocal : ∀ p ∈ P, ∀ w ∈ places p,
      |δ p w-e p w*(padicValInt p N:ℝ)| ≤ (c*(padicValInt p g:ℝ)+b p)*e p w)
    (hΔ : Δ = ∑ p ∈ P, ((∑ w ∈ places p, δ p w*f p w)/d)*Real.log p) :
    |Δ-Real.log (|(N:ℝ)|)| ≤ c*Real.log |(g:ℝ)|+∑ p ∈ P, b p*Real.log p := by
  have h := normalized_comparison P places hd
    (fun p hp => add_nonneg (mul_nonneg hc (by positivity)) (hb p hp)) hf hprime hN hdegree hlocal hΔ
  have heq : (∑ p ∈ P, (c*(padicValInt p g:ℝ)+b p)*Real.log p) =
      c*Real.log |(g:ℝ)|+∑ p ∈ P, b p*Real.log p := by
    simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    rw [← log_valuation_sum P hprime hg]
  rwa [heq] at h

theorem finite_mass_lower {Δ D H A c logg C r0 : ℝ}
    (hc : |Δ-D| ≤ c*logg+C) (hD : D = 21*H+A+r0) :
    21*H+A-c*logg-(C-r0) ≤ Δ := by
  have h := (abs_le.mp hc).1; linarith
end ArithCoh.Parshin.ModuliChart
