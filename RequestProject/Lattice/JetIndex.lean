module

public import RequestProject.Lattice.JetTheta

/-!
# The exact finite-jet upper bound (P.10, index part)

For a closed point `z` on a regular arithmetic surface, the associated graded ring of the
two-dimensional regular local ring is `k(z)[x, y]`, so `m^j/m^{j+1}` has dimension `j + 1`
(the number of monomials of degree `j` in two variables) and
`length(O/m^m) = ∑_{j<m} (j+1) = binom(m+1, 2)`. The restriction sequence embeds
`E/E_m` into `H⁰(L ⊗ O/m^m)`, a module of that length over `k(z)`, hence of cardinality
`q_z^{binom(m+1,2)}`. We formalize the counting and the resulting index bound, and combine it
with the theta response bounds already proved in `JetTheta.lean`.
-/

@[expose] public section

noncomputable section

open Module Submodule Real

namespace ArithCoh

/-- The number of monomials `x^i y^k` of degree `j` in two variables is `j + 1`. -/
theorem card_monomials_deg (j : ℕ) : (Finset.antidiagonal j).card = j + 1 :=
  Finset.Nat.card_antidiagonal j

/-- **P.10 (length count).** `∑_{j<m} #{monomials of degree j in x, y} = binom(m+1, 2)`: the
length of `O/m^m` for a two-dimensional regular local ring. -/
theorem jet_length (m : ℕ) :
    ∑ j ∈ Finset.range m, (Finset.antidiagonal j).card = (m + 1).choose 2 := by
  simp only [Finset.Nat.card_antidiagonal]
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]
    ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  (Λ Λ' : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  [DiscreteTopology Λ'] [IsZLattice ℝ Λ']

/-- **P.10 (exact finite-jet upper bound).** Let `Λ' = E_m ≤ Λ = E` be full lattices with the same
metric. Suppose the restriction map embeds `E/E_m` into a finite group `Q = H⁰(L ⊗ O/m_z^m)` of
cardinality at most `q_z^{binom(m+1,2)}` (`q_z` the residue cardinality). Then
`log [E : E_m] ≤ binom(m+1, 2) log q_z`, and for every `t > 0`,
`0 ≤ log Θ_E(t) - log Θ_{E_m}(t) ≤ log [E : E_m] ≤ binom(m+1, 2) log q_z`. -/
theorem jet_index_bound (h : Λ' ≤ Λ) {q m : ℕ} (Q : Type*) [AddGroup Q] [Finite Q]
    (hQ : Nat.card Q ≤ q ^ ((m + 1).choose 2))
    (f : (Λ.toAddSubgroup ⧸ Λ'.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) →+ Q)
    (hf : Function.Injective f) {t : ℝ} (ht : 0 < t) :
    Real.log (Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup) ≤ (m + 1).choose 2 * Real.log q ∧
      0 ≤ Real.log (theta Λ t) - Real.log (theta Λ' t) ∧
      Real.log (theta Λ t) - Real.log (theta Λ' t) ≤ (m + 1).choose 2 * Real.log q := by
  have hidx : Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup ≤ q ^ ((m + 1).choose 2) := by
    rw [AddSubgroup.relIndex, AddSubgroup.index]
    exact (Nat.card_le_card_of_injective f hf).trans hQ
  have hpos : (0 : ℝ) < Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup := by
    exact_mod_cast relIndex_pos Λ Λ' h
  have hlog : Real.log (Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup) ≤
      (m + 1).choose 2 * Real.log q := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpos (by exact_mod_cast hidx)
  obtain ⟨h1, h2⟩ := jet_theta_bounds Λ Λ' h ht
  exact ⟨hlog, h1, h2.trans hlog⟩

end ArithCoh
