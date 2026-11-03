import RequestProject.Parshin.PicardReducedBoundary.Budgets

set_option autoImplicit false
namespace ArithCoh.Parshin.short_cut_round

/-- Numerical pullback of the primitive divisor formula; no moduli divisor is assumed constructed. -/
def primitiveOrder (hyper nonsep sep : ℕ) : ℕ := 2*hyper+2*nonsep+6*sep
lemma separating_order (n : ℕ) : primitiveOrder 0 0 n=6*n := by
  simp [primitiveOrder]

/-- Degree normalization over all places above one rational prime.
The local geometric contact and divisor identification remain displayed inputs. -/
theorem primitive_local_budget {ι : Type*} (S : Finset ι)
    (e n hyper nonsep ord : ι→ℕ) (f : ι→ℝ) (k : ℕ) (d L : ℝ)
    (hd : 0<d) (hL : 0≤L) (hf : ∀ w ∈ S, 0≤f w)
    (he : ∀ w ∈ S, 0<e w) (hn : ∀ w ∈ S, 6*n w=e w*k)
    (hdegree : ∑ w ∈ S, (e w:ℝ)*f w=d)
    (hhyper : ∀ w ∈ S, hyper w=0) (hsep : ∀ w ∈ S, nonsep w=0)
    (hord : ∀ w ∈ S, ord w=primitiveOrder (hyper w) (nonsep w) (n w)) :
    L/d*(∑ w ∈ S, (ord w:ℝ)*f w)=(k:ℝ)*L ∧
    L/d*(∑ w ∈ S, (n w:ℝ)*f w)=(k:ℝ)/6*L := by
  have ht := (PicardReducedBoundary.local_budgets S e n f k d L hd hL hf he hn hdegree).1
  refine ⟨?_,ht⟩
  have ho : (∑ w ∈ S, (ord w:ℝ)*f w)=6*(∑ w ∈ S, (n w:ℝ)*f w) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [hord w hw,hhyper w hw,hsep w hw,separating_order]
    push_cast
    ring
  rw [ho]
  linear_combination 6*ht

lemma global_primitive_degree {ι : Type*} (S : Finset ι) (cost thick : ι→ℝ)
    (h : ∀ p ∈ S, cost p=6*thick p) :
    (∑ p ∈ S, cost p)=6*(∑ p ∈ S, thick p) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl h

/-- Positive hyperelliptic or nonseparating contact cannot be silently discarded. -/
lemma contact_correction (h n s : ℕ) :
    primitiveOrder h n s=6*s+2*h+2*n := by unfold primitiveOrder; omega
end ArithCoh.Parshin.short_cut_round
