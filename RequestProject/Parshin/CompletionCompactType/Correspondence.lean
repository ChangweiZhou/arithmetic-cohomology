module
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CompletionCompactType

section Groups
variable {J T : Type*} [AddCommGroup J] [AddCommGroup T]

/-- Actual group maps, not their tangent-space specializations. The full quotient
relation must come from the geometric Picard correspondence. -/
theorem three_norm_sum (τ σ ρ : J →+ J)
    (hfull : ∀ x, x + τ x + σ x + ρ x = 0) (x : J) :
    (x+τ x)+(x+σ x)+(x+ρ x) = 2 • x := by
  rw [two_nsmul]
  calc
    _ = (x+x)+(x+τ x+σ x+ρ x) := by abel
    _ = x+x := by rw [hfull]; simp

/-- Restricting the sum-of-norms identity to a torus killed by every quotient. -/
theorem restriction_killed {I : Type*} [Fintype I]
    (N : I → J →+ J) (ι : T →+ J) (m : ℕ)
    (hsum : ∀ x, ∑ i, N i x = m • x)
    (hzero : ∀ i t, N i (ι t) = 0) (hinj : Function.Injective ι) (t : T) :
    m • t = 0 := by
  apply hinj
  rw [map_nsmul, map_zero, ← hsum]
  simp [hzero]

/-- A nonzero multiplication witness rules out a torus with these restrictions.
A geometric application must supply the embedding and the witness on the torus
functor (or a suitable field extension), not just on rational points. -/
theorem no_multiplication_witness {I : Type*} [Fintype I]
    (N : I → J →+ J) (ι : T →+ J) (m : ℕ)
    (hsum : ∀ x, ∑ i, N i x = m • x)
    (hzero : ∀ i t, N i (ι t) = 0) (hinj : Function.Injective ι) :
    ¬ ∃ t : T, m • t ≠ 0 := by
  rintro ⟨t, ht⟩
  exact ht (restriction_killed N ι m hsum hzero hinj t)

/-- Integral pullback/trace maps force the lattice sandwich mΛ ⊆ B ⊆ Λ.
Membership in B must be established for the actual integral pullbacks. -/
theorem integral_sandwich {I : Type*} [Fintype I] {H : I → Type*}
    [∀ i, AddCommGroup (H i)] (P : ∀ i, H i →+ J) (Tr : ∀ i, J →+ H i)
    (B : AddSubgroup J) (m : ℕ)
    (hP : ∀ i x, P i x ∈ B)
    (hnorm : ∀ x, ∑ i, P i (Tr i x) = m • x) (x : J) : m • x ∈ B := by
  rw [← hnorm]
  exact B.sum_mem (fun i _ => hP i (Tr i x))
end Groups

/-- Coordinate functions of the split one-dimensional torus. Integer exponents
allow inversion, so this proves nonconstancy even in positive characteristic. -/
theorem torus_multiplication_nonconstant {R : Type*} [CommRing R] [Nontrivial R]
    (m : ℕ) (hm : 0 < m) :
    (AddMonoidAlgebra.single (1 : ℤ) (1 : R))^m ≠
      (1 : AddMonoidAlgebra R ℤ) := by
  intro h
  simp only [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, mul_one] at h
  change Finsupp.single (m : ℤ) (1 : R) = Finsupp.single 0 1 at h
  have hn : (m : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hc := congrArg (fun f : ℤ →₀ R => f (m : ℤ)) h
  exact one_ne_zero (by simpa only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hn] using hc)

/-- Subdividing a node preserves the connected graph's E-V+1 count.
This arithmetic statement does not construct the stable dual graph. -/
theorem subdivision_preserves_cycle_count (edges vertices : ℕ) :
    ((edges+1 : ℤ) - (vertices+1) + 1) = (edges : ℤ)-vertices+1 := by ring

/-- Once geometry proves every node separates, its weighted nonseparating
contribution vanishes, regardless of node thicknesses. -/
theorem nonseparating_total_zero {E : Type*} [Fintype E]
    (separating : E → Prop) [DecidablePred separating] (thickness : E → ℝ)
    (h : ∀ e, separating e) :
    (∑ e, if separating e then 0 else thickness e) = 0 := by simp [h]
end ArithCoh.Parshin.CompletionCompactType
