import RequestProject.Parshin.AbsoluteBudgetCorestriction.CertifiedSupport
import RequestProject.Parshin.AbsoluteBudgetCorestriction.SquareWitness
import RequestProject.Parshin.AbsoluteBudgetCorestriction.FastPrimality
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.IntrinsicDescent.UnitSupport
open ArithCoh.Parshin.AbsoluteBudgetCorestriction

def primes (B u v delta : ℕ) : Finset ℕ :=
  (Support.contactPrimes B delta).filter (fun p => u % p ≠ 0 ∧ v % p ≠ 0)
def O2unit (B u v delta : ℕ) : ℝ := ∑ p ∈ primes B u v delta, Real.log (p:ℝ)
def fixed : Finset ℕ := {5,7,17,41,97,113}

theorem member (p e cof B u v delta : ℕ) (hp : Nat.Prime p)
    (h5 : 5 ≤ p) (he : e % 2=1) (hfac : B=p^e*cof) (hcof : cof % p ≠ 0)
    (hdelta : delta % p ≠ 0) (hu : u % p ≠ 0) (hv : v % p ≠ 0) :
    p ∈ primes B u v delta :=
  Finset.mem_filter.mpr ⟨Support.contact_certificate_member p e cof B delta hp h5 he hfac hcof hdelta,hu,hv⟩

theorem partial_log (s : Finset ℕ) (B u v delta : ℕ) (hs : s ⊆ primes B u v delta) :
    Real.log (((∏ p ∈ s, p):ℕ):ℝ) ≤ O2unit B u v delta := by
  have h5 : ∀ p ∈ primes B u v delta, 5 ≤ p := by
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
  rw [Support.log_product s (fun p hp => by have := h5 p (hs hp); omega)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun p hp _ => Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by have := h5 p hp; omega)))

/-- Set-theoretic loss bound; the actual coefficient argument supplies the
exception-set inclusion, which is not an assumption about polynomial square parts. -/
theorem fixed_loss (B u v delta : ℕ)
    (hfixed : Support.contactPrimes B delta \ primes B u v delta ⊆ fixed) :
    Support.O2 B delta-O2unit B u v delta ≤ ∑ p ∈ fixed, Real.log (p:ℝ) := by
  have hsub : primes B u v delta ⊆ Support.contactPrimes B delta := Finset.filter_subset _ _
  have heq := Finset.sum_sdiff (f:=fun p : ℕ => Real.log (p:ℝ)) hsub
  have hh : (∑ p ∈ Support.contactPrimes B delta \ primes B u v delta, Real.log (p:ℝ)) ≤ ∑ p ∈ fixed, Real.log (p:ℝ) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hfixed (fun p hp _ => Real.log_nonneg (by simp [fixed] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num))
  unfold Support.O2 O2unit
  linarith

theorem fixed_log : (∑ p ∈ fixed, Real.log (p:ℝ))=Real.log ((5*7*17*41*97*113:ℕ):ℝ) := by
  symm
  have hp : (∏ p ∈ fixed, p)=(5*7*17*41*97*113:ℕ) := by decide +kernel
  rw [← hp,Support.log_product fixed]
  intro p hp
  simp [fixed] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
end ArithCoh.Parshin.IntrinsicDescent.UnitSupport
