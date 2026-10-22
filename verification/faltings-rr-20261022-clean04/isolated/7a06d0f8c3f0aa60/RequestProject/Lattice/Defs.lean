module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.NormCast

/-!
# Euclidean lattices, their duals, and theta functions

Basic definitions for the "finite lattice library" of the manuscript
(Chapter "Gaussian lattices and the three theta channels").

A *Euclidean lattice* is a discrete `ℤ`-submodule `Λ` of a finite-dimensional real inner
product space `V` which spans `V` over `ℝ` (Mathlib's `IsZLattice ℝ Λ`).
-/

@[expose] public section

noncomputable section

open Module Submodule Real

namespace ArithCoh

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The dual lattice `Λ^# = {y : ⟪x, y⟫ ∈ ℤ for all x ∈ Λ}`. -/
def dualLattice (Λ : Submodule ℤ V) : Submodule ℤ V where
  carrier := {y | ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ x y = n}
  add_mem' {a b} ha hb x hx := by
    obtain ⟨m, hm⟩ := ha x hx
    obtain ⟨n, hn⟩ := hb x hx
    exact ⟨m + n, by rw [inner_add_right, hm, hn]; push_cast; ring⟩
  zero_mem' x _ := ⟨0, by simp⟩
  smul_mem' c a ha x hx := by
    obtain ⟨m, hm⟩ := ha x hx
    refine ⟨c * m, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, hm]; push_cast; ring

lemma mem_dualLattice {Λ : Submodule ℤ V} {y : V} :
    y ∈ dualLattice Λ ↔ ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ x y = n := Iff.rfl

/-- The Gaussian theta function `Θ_Λ(t) = ∑_{v ∈ Λ} exp(-π t ‖v‖²)`. -/
def theta (Λ : Submodule ℤ V) (t : ℝ) : ℝ :=
  ∑' v : Λ, Real.exp (-π * t * ‖(v : V)‖ ^ 2)

/-- The theta number `h⁰_θ(Λ) = log Θ_Λ(1)`. -/
def h0 (Λ : Submodule ℤ V) : ℝ := Real.log (theta Λ 1)

/-- The theta number `h¹_θ(Λ) = h⁰_θ(Λ^#)`. -/
def h1 (Λ : Submodule ℤ V) : ℝ := h0 (dualLattice Λ)

/-- The first minimum `λ₁(Λ)`: the infimum of the norms of the nonzero lattice vectors. -/
def firstMinimum (Λ : Submodule ℤ V) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ Λ, v ≠ 0 ∧ ‖v‖ = r}

/-- The `k`-th successive minimum `λ_k(Λ)`: the least radius `r ≥ 0` such that the lattice vectors
of norm at most `r` contain `k` real-linearly independent vectors. -/
def successiveMinimum (Λ : Submodule ℤ V) (k : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ k ≤ finrank ℝ (span ℝ {v : V | v ∈ Λ ∧ ‖v‖ ≤ r})}

end ArithCoh
