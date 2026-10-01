module

public import RequestProject.Lattice.Gaussian

/-!
# The associated-graded theta triple (T.04), numerical degree reversal (T.05) and the theta
Euler formula (T.06)

The coherent input is recorded, at the numerical level, by the two free Hermitian rows
`A = H⁰(X, L)` and `F = H¹(X, L)_fr`, realized as full Euclidean lattices, together with the
finite torsion group `T = H¹(X, L)_tors`.  The universal-coefficient form of Serre duality
(Proposition C.04, which depends on the foundational input F.01) identifies the rows of the dual
coefficient `L^⋆` with `(F^#, A^#, T^D)`; this identification is taken as the *definition* of the
partner rows below, so T.05 is the purely numerical deduction made in the manuscript.
-/

@[expose] public section

noncomputable section

open Module Submodule Real

namespace ArithCoh

variable {VA VF : Type*}
  [NormedAddCommGroup VA] [InnerProductSpace ℝ VA] [FiniteDimensional ℝ VA]
  [NormedAddCommGroup VF] [InnerProductSpace ℝ VF] [FiniteDimensional ℝ VF]

/-- **T.04.** `h⁰_θ(X, L̄) = h⁰_θ(A)`. -/
def thetaH0 (A : Submodule ℤ VA) : ℝ := h0 A

/-- **T.04.** `h¹_θ(X, L̄) = h⁰_θ(A^#) + h⁰_θ(F) + log #T`. -/
def thetaH1 (A : Submodule ℤ VA) (F : Submodule ℤ VF) (T : Type*) : ℝ :=
  h0 (dualLattice A) + h0 F + Real.log (Nat.card T)

/-- **T.04.** `h²_θ(X, L̄) = h⁰_θ(F^#)`. -/
def thetaH2 (F : Submodule ℤ VF) : ℝ := h0 (dualLattice F)

variable (A : Submodule ℤ VA) [DiscreteTopology A] [IsZLattice ℝ A]
  (F : Submodule ℤ VF) [DiscreteTopology F] [IsZLattice ℝ F]
  (T : Type*) [AddCommGroup T] [Finite T]

/-- **T.05 (numerical degree reversal).** For the partner rows `A⋆ = F^#`, `F⋆ = A^#`,
`T⋆ = T^D = Hom(T, ℂ^×)` supplied by the universal-coefficient sequence,
`h^i_θ(L̄) = h^{2-i}_θ(L̄^⋆)` for `i = 0, 1, 2`. -/
theorem numerical_degree_reversal :
    thetaH0 A = thetaH2 (dualLattice A) ∧
    thetaH1 A F T = thetaH1 (dualLattice F) (dualLattice A) (AddChar T ℂ) ∧
    thetaH2 F = thetaH0 (dualLattice F) := by
  have hT : Nat.card (AddChar T ℂ) = Nat.card T := by
    have := Fintype.ofFinite T
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]
  refine ⟨?_, ?_, rfl⟩
  · rw [thetaH0, thetaH2, dualLattice_dualLattice]
  · rw [thetaH1, thetaH1, dualLattice_dualLattice, hT]
    ring

variable [MeasurableSpace VA] [BorelSpace VA] [MeasurableSpace VF] [BorelSpace VF]

/-- **T.06 (exact theta Euler formula, covolume form).**
`χ_θ = h⁰_θ - h¹_θ + h²_θ = -log covol(A) + log covol(F) - log #T`. -/
theorem theta_euler :
    thetaH0 A - thetaH1 A F T + thetaH2 F =
      -Real.log (ZLattice.covolume A) + Real.log (ZLattice.covolume F) -
        Real.log (Nat.card T) := by
  have hA := (lattice_riemann_roch A).1
  have hF := (lattice_riemann_roch F).1
  rw [h1] at hA hF
  rw [thetaH0, thetaH1, thetaH2]
  linarith

end ArithCoh
