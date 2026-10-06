module
public import RequestProject.Parshin.AllPrime.Comparison
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Atlas
open ArithCoh.Parshin.AllPrime
variable {E D : Type*} [DecidableEq E] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
theorem hodge_index_comparison
    (order : E → D →+ ℤ) (prime : E → ℕ) (multiplicity : E → ℤ) (fiber : ℕ → D)
    (W : D) (a : E →₀ ℤ)
    (hW : ∀ e, order e W = a e) (hm : ∀ e, 0 < multiplicity e)
    (hfiber : ∀ e p, order e (fiber p) = if prime e = p then multiplicity e else 0)
    (hnormal : ∀ d : D, (∀ e, 0 ≤ order e d) → 0 ≤ d)
    {F : Type*} (P : Finset ℕ) (places : ℕ → Finset F)
    (pullback : ℕ → F → D →+ ℤ) (ramification residueDegree : ℕ → F → ℕ)
    {d : ℕ} (hd : 0 < d) {δ : ℕ → F → ℝ} {J : ℝ}
    (hprime : ∀ p ∈ P, p.Prime)
    (hvertical : primeSupport a prime ⊆ P)
    (hpositive : ∀ p ∈ P, ∀ w ∈ places p, ∀ D₁, 0 ≤ D₁ → 0 ≤ pullback p w D₁)
    (hpull : ∀ p ∈ P, ∀ w ∈ places p, ∀ q,
      pullback p w (fiber q) = if q = p then (ramification p w:ℤ) else 0)
    (hdegree : ∀ p ∈ P, ∑ w ∈ places p, ramification p w*residueDegree p w = d)
    (hlocal : ∀ p ∈ P, ∀ w ∈ places p,
      δ p w = (pullback p w W:ℝ))
    (hJ : J = ∑ p ∈ P,
      ((∑ w ∈ places p, δ p w*(residueDegree p w:ℝ))/(d:ℝ))*Real.log p) :
    |J| ≤ modelConstant a prime := by
  have h := boundary_comparison order prime multiplicity fiber W a hW hm hfiber hnormal
    P places pullback ramification residueDegree hd (N := 1) (δ := δ) (Δ := J)
    (by norm_num) hprime (by simp) hvertical hpositive hpull hdegree
    (by simpa using hlocal) hJ
  simpa using h
theorem hodge_index_nonnegative_bounded {J C : ℝ} (hJ : 0 ≤ J) (hbound : |J| ≤ C) :
    0 ≤ J ∧ J ≤ C := ⟨hJ,(le_abs_self J).trans hbound⟩
end ArithCoh.Parshin.Atlas
