module
public import RequestProject.Parshin.K4Pencil
public import Mathlib.Tactic
/-! Finite coefficient control for vertical Cartier divisors.
`D` represents the group of vertical Cartier divisors on one fixed model.
The coefficient criterion and positivity of trait pullback are standard
normal-scheme inputs. Neither a trait bound nor an arithmetic comparison
bound is assumed. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.AllPrime

variable {E : Type*} [DecidableEq E]
def primeSupport (a : E →₀ ℤ) (prime : E → ℕ) := a.support.image prime
def fiberCost (a : E →₀ ℤ) (prime : E → ℕ) (p : ℕ) : ℕ :=
  ∑ e ∈ a.support.filter (fun e => prime e = p), (a e).natAbs

theorem fiberCost_zero {a : E →₀ ℤ} {prime : E → ℕ} {p : ℕ}
    (hp : p ∉ primeSupport a prime) : fiberCost a prime p = 0 := by
  unfold fiberCost
  apply Finset.sum_eq_zero
  intro e he
  rcases Finset.mem_filter.mp he with ⟨ha,he⟩
  exact False.elim (hp (Finset.mem_image.mpr ⟨e,ha,he⟩))

theorem coefficient_cost (a : E →₀ ℤ) (prime : E → ℕ) (e : E) :
    |a e| ≤ (fiberCost a prime (prime e):ℤ) := by
  by_cases he : e ∈ a.support
  · have h := Finset.single_le_sum (s := a.support.filter (fun j => prime j = prime e)) (f := fun e => (a e).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨he,rfl⟩)
    have h' : (a e).natAbs ≤ fiberCost a prime (prime e) := h
    rw [← Int.natCast_natAbs]
    exact_mod_cast h'
  · simp [Finsupp.notMem_support_iff.mp he]

theorem coefficient_domination (a : E →₀ ℤ) (prime : E → ℕ) (e : E)
    {m : ℤ} (hm : 0 < m) : |a e| ≤ (fiberCost a prime (prime e):ℤ)*m := by
  have h := coefficient_cost a prime e
  have hc : (0:ℤ) ≤ fiberCost a prime (prime e) := by positivity
  have hmore : (fiberCost a prime (prime e):ℤ) ≤ (fiberCost a prime (prime e):ℤ)*m := by
    nlinarith
  exact h.trans hmore

section Cartier
variable {D : Type*} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    (order : E → D →+ ℤ) (prime : E → ℕ) (multiplicity : E → ℤ)
    (fiber : ℕ → D)

def dominatingFiber (a : E →₀ ℤ) : D :=
  ∑ p ∈ primeSupport a prime, fiberCost a prime p • fiber p

theorem dominatingFiber_order (a : E →₀ ℤ) (e : E)
    (hf : ∀ e p, order e (fiber p) = if prime e = p then multiplicity e else 0) :
    order e (dominatingFiber prime fiber a) =
      (fiberCost a prime (prime e):ℤ)*multiplicity e := by
  unfold dominatingFiber
  simp only [map_sum,map_nsmul,hf,nsmul_eq_mul]
  rw [Finset.sum_eq_single (prime e)]
  · simp
  · intro p hp hne
    simp [Ne.symm hne]
  · intro hp
    rw [fiberCost_zero hp]
    simp

/-- Finitely supported vertical coefficients give a fixed effective fiber
bound. The normality criterion converts coefficient effectivity to Cartier
effectivity on the chosen model. -/
theorem vertical_domination {W : D} (a : E →₀ ℤ)
    (hW : ∀ e, order e W = a e)
    (hm : ∀ e, 0 < multiplicity e)
    (hf : ∀ e p, order e (fiber p) = if prime e = p then multiplicity e else 0)
    (hnormal : ∀ d : D, (∀ e, 0 ≤ order e d) → 0 ≤ d) :
    0 ≤ dominatingFiber prime fiber a+W ∧
      0 ≤ dominatingFiber prime fiber a-W := by
  have hcoeff (e : E) := coefficient_domination a prime e (hm e)
  constructor
  · apply hnormal
    intro e
    rw [map_add,dominatingFiber_order order prime multiplicity fiber a e hf,hW]
    linarith [neg_abs_le (a e),hcoeff e]
  · apply hnormal
    intro e
    rw [map_sub,dominatingFiber_order order prime multiplicity fiber a e hf,hW]
    linarith [le_abs_self (a e),hcoeff e]

/-- Effective Cartier pullbacks have nonnegative order on a trait whose
characteristic-zero generic point avoids the vertical support. -/
theorem trait_bound {W : D} (a : E →₀ ℤ)
    (hW : ∀ e, order e W = a e) (hm : ∀ e, 0 < multiplicity e)
    (hf : ∀ e p, order e (fiber p) = if prime e = p then multiplicity e else 0)
    (hnormal : ∀ d : D, (∀ e, 0 ≤ order e d) → 0 ≤ d)
    (pullback : D →+ ℤ) (hpositive : ∀ d, 0 ≤ d → 0 ≤ pullback d)
    (p : ℕ) (ramification : ℕ)
    (hpull : ∀ q, pullback (fiber q) = if q = p then (ramification:ℤ) else 0) :
    |pullback W| ≤ (fiberCost a prime p:ℤ)*ramification := by
  have hdom := vertical_domination order prime multiplicity fiber a hW hm hf hnormal
  have hlo := hpositive _ hdom.1
  have hhi := hpositive _ hdom.2
  have hb : pullback (dominatingFiber prime fiber a) =
      (fiberCost a prime p:ℤ)*ramification := by
    unfold dominatingFiber
    simp only [map_sum,map_nsmul,hpull,nsmul_eq_mul]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q hq hne
      simp [hne]
    · intro hp
      rw [fiberCost_zero hp]
      simp
  rw [map_add,hb] at hlo
  rw [map_sub,hb] at hhi
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Cartier
end ArithCoh.Parshin.AllPrime
