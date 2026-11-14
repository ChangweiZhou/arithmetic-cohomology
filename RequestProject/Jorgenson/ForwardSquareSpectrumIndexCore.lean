module

public import RequestProject.Jorgenson.ForwardFlatTorusFourierModes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Tactic.FinCases

/-! Exact public-declaration extraction for the ORIGINAL square spectrum index.
The frequency, eigenvalue, positive-index and Epstein kernel declarations,
and both zero-mode equivalences, are copied without body changes from
existing original modules. Their compatibility facades keep old imports.
No closed operator, spectrum or zeta continuation is replaced or assumed. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*}

def PositiveIndex (eigenvalue : ι → ℝ) := {i : ι // eigenvalue i ≠ 0}

end ArithCoh.Jorgenson.ForwardHeatZeta

namespace ArithCoh.Jorgenson.ForwardFlatTorus

abbrev FlatTorusFrequency := Fin 2 → ℤ

def squareEigenvalue (k : FlatTorusFrequency) : ℝ :=
  flatTorusEigenvalue 0 1 (k 0) (k 1)

theorem flatTorusEigenvalue_eq_zero_iff (a b u v : ℝ) (hb : b ≠ 0) :
    flatTorusEigenvalue a b u v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have hu : u = 0 := by
      by_contra hu
      exact (ne_of_gt (flatTorusEigenvalue_pos a b u v hb (Or.inl hu))) h
    have hv : v = 0 := by
      by_contra hv
      exact (ne_of_gt (flatTorusEigenvalue_pos a b u v hb (Or.inr hv))) h
    exact ⟨hu, hv⟩
  · rintro ⟨rfl, rfl⟩
    simp [flatTorusEigenvalue]

theorem flatTorusFrequencyEigenvalue_zero_iff (a b : ℝ) (hb : b ≠ 0)
    (k : FlatTorusFrequency) :
    flatTorusEigenvalue a b (k 0) (k 1) = 0 ↔ k = 0 := by
  rw [flatTorusEigenvalue_eq_zero_iff a b _ _ hb]
  simp only [Int.cast_eq_zero]
  constructor
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · intro h
    subst k
    simp

end ArithCoh.Jorgenson.ForwardFlatTorus

namespace ArithCoh.Jorgenson.ForwardSquareEpstein

/-- Literal original Euclidean square-lattice Dirichlet kernel.
The real power of the zero quadratic form is zero for s>0. -/
def originalSquareEpsteinKernel (s : ℝ) (p : ℤ × ℤ) : ℝ :=
  (1 / ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ s

/-- The genuine unrestricted square lattice sum, not the target row
formula or an artificially continued zeta function. -/
def originalSquareEpsteinSeries (s : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, originalSquareEpsteinKernel s p

end ArithCoh.Jorgenson.ForwardSquareEpstein
