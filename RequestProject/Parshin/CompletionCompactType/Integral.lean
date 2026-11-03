module
public import Mathlib.RingTheory.Length
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CompletionCompactType
section
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Integral pullback and trace on the actual lattices imply annihilation of
 their actual module quotient. No decomposition in residue characteristic two. -/
theorem integral_quotient_killed {I : Type*} [Fintype I] {H : I → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    (P : ∀ i, H i →ₗ[R] L) (Tr : ∀ i, L →ₗ[R] H i)
    (B : Submodule R L) (m : R) (hP : ∀ i x, P i x ∈ B)
    (hnorm : ∀ x, ∑ i, P i (Tr i x) = m • x) (q : L ⧸ B) : m • q = 0 := by
  refine Submodule.Quotient.induction_on B q ?_
  intro x
  rw [← Submodule.Quotient.mk_smul]
  apply (Submodule.Quotient.mk_eq_zero B).2
  rw [← hnorm]
  exact B.sum_mem (fun i _ => hP i (Tr i x))

/-- Length decreases along the actual quotient induced by a lattice sandwich. -/
theorem sandwich_length_bound (C B : Submodule R L) (h : C ≤ B) :
    Module.length R (L ⧸ B) ≤ Module.length R (L ⧸ C) :=
  Module.length_le_of_surjective (Submodule.factor h) (Submodule.factor_surjective h)

/-- If the scalar quotient has the expected free-DVR length, the middle lattice
inherits it. The scalar quotient length still needs a geometric DVR instance. -/
theorem rank_valuation_length_bound (C B : Submodule R L) (h : C ≤ B)
    (g v : ℕ) (hscalar : Module.length R (L ⧸ C) = (g*v : ℕ)) :
    Module.length R (L ⧸ B) ≤ (g*v : ℕ) := by
  rw [← hscalar]
  exact sandwich_length_bound C B h
end

/-- Real normalization of a degree/ramification-weighted length bound. -/
theorem normalized_length_bound (length e g : ℝ) (he : 0 < e)
    (h0 : 0 ≤ length) (hbound : length ≤ g*e) :
    0 ≤ length/e ∧ length/e ≤ g := by
  constructor
  · exact div_nonneg h0 (le_of_lt he)
  · exact (div_le_iff₀ he).2 hbound
end ArithCoh.Parshin.CompletionCompactType
