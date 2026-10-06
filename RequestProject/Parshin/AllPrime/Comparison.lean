module
public import RequestProject.Parshin.AllPrime.Normalized
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.AllPrime
variable {E D : Type*} [DecidableEq E] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

def modelConstant (a : E →₀ ℤ) (prime : E → ℕ) : ℝ :=
  ∑ p ∈ primeSupport a prime, (fiberCost a prime p:ℝ)*Real.log p

theorem modelConstant_nonnegative (a : E →₀ ℤ) (prime : E → ℕ)
    (hprime : ∀ p ∈ primeSupport a prime, p.Prime) : 0 ≤ modelConstant a prime := by
  apply Finset.sum_nonneg
  intro p hp
  apply mul_nonneg (by positivity)
  apply Real.log_nonneg
  exact_mod_cast (hprime p hp).one_le

theorem modelConstant_sum (a : E →₀ ℤ) (prime : E → ℕ) (P : Finset ℕ)
    (hP : primeSupport a prime ⊆ P) :
    modelConstant a prime = ∑ p ∈ P, (fiberCost a prime p:ℝ)*Real.log p := by
  unfold modelConstant
  apply Finset.sum_subset hP
  intro p hp hnot
  rw [fiberCost_zero hnot]
  simp

/-- The all-prime numerical comparison is derived from one vertical Cartier
system, effective pullback, local boundary orders and the normalized degree
formula. The final discrepancy inequality is not an input. -/
theorem boundary_comparison
    (order : E → D →+ ℤ) (prime : E → ℕ) (multiplicity : E → ℤ) (fiber : ℕ → D)
    (W : D) (a : E →₀ ℤ)
    (hW : ∀ e, order e W = a e) (hm : ∀ e, 0 < multiplicity e)
    (hfiber : ∀ e p, order e (fiber p) = if prime e = p then multiplicity e else 0)
    (hnormal : ∀ d : D, (∀ e, 0 ≤ order e d) → 0 ≤ d)
    {F : Type*} (P : Finset ℕ) (places : ℕ → Finset F)
    (pullback : ℕ → F → D →+ ℤ) (ramification residueDegree : ℕ → F → ℕ)
    {d : ℕ} (hd : 0 < d) {N : ℤ} (_hN : N ≠ 0) {δ : ℕ → F → ℝ} {Δ : ℝ}
    (hprime : ∀ p ∈ P, p.Prime)
    (hcontains : N.natAbs.primeFactors ⊆ P) (hvertical : primeSupport a prime ⊆ P)
    (hpositive : ∀ p ∈ P, ∀ w ∈ places p, ∀ D₁, 0 ≤ D₁ → 0 ≤ pullback p w D₁)
    (hpull : ∀ p ∈ P, ∀ w ∈ places p, ∀ q,
      pullback p w (fiber q) = if q = p then (ramification p w:ℤ) else 0)
    (hdegree : ∀ p ∈ P, ∑ w ∈ places p, ramification p w*residueDegree p w = d)
    (hlocal : ∀ p ∈ P, ∀ w ∈ places p,
      δ p w = (ramification p w:ℝ)*(padicValInt p N:ℝ)+(pullback p w W:ℝ))
    (hΔ : Δ = ∑ p ∈ P,
      ((∑ w ∈ places p, δ p w*(residueDegree p w:ℝ))/(d:ℝ))*Real.log p) :
    |Δ-Real.log (|(N:ℝ)|)| ≤ modelConstant a prime := by
  rw [modelConstant_sum a prime P hvertical]
  apply normalized_comparison P places
    (e := fun p w => (ramification p w:ℝ)) (f := fun p w => (residueDegree p w:ℝ))
    (c := fun p => (fiberCost a prime p:ℝ)) (d := (d:ℝ)) (δ := δ) (Δ := Δ) (N := N)
  · exact_mod_cast hd
  · intro p hp; positivity
  · intro p hp w hw; positivity
  · exact hprime
  · exact hcontains
  · intro p hp
    exact_mod_cast hdegree p hp
  · intro p hp w hw
    rw [hlocal p hp w hw]
    simp only [add_sub_cancel_left]
    have h := trait_bound order prime multiplicity fiber a hW hm hfiber hnormal
      (pullback p w) (hpositive p hp w hw) p (ramification p w) (hpull p hp w hw)
    exact_mod_cast h
  · exact hΔ
end ArithCoh.Parshin.AllPrime
