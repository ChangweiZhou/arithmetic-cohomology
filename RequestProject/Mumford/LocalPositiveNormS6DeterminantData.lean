module

public import RequestProject.Mumford.LocalPositiveNormDeterminantIdeal
public import RequestProject.SerreLambda.ArithmeticSerreDeterminant

/-!
# The LOCAL positive finite-divisor norm on original S6 determinant DATA

The previous module constructed the nontrivial actual map

    det_R(T) tensor det_R(P)^dual
       ~= det_R(P) tensor det_R(B)^dual

in the ORIGINAL determinant-ideal presentation
`detIdeal c (canLattice R K M)` for the true multiplication
m : P tensor_B P ~= T. It proved independence of auxiliary
integral bases.

The arithmetic S6 determinant does not use an abstract exterior
line: it uses `SerreLambda.IntegralDeterminantData.ofBasis`,
which retains the generic reference basis `c` and fixes its
literal integral determinant lattice by the equality field
`lattice_eq`.

This module performs that final LOCAL type-level attachment. The
two formulations have the SAME integral lattice, not just the same
class in Pic(R). The displayed map is the existing actual positive
norm map transported across those proved lattice equalities, with
no independent determinant equivalence supplied.

The map also inherits independence of the auxiliary finite-algebra
basis, and is explicitly in the positive Q2/Q1 direction.

Important scope: R here is a LOCAL Dedekind domain with fraction field
K. It is NOT yet the number-field global `O_K`. The upcoming
gluing must localize the actual finite-projective original divisor
modules (proved in `OriginalS6DivisorFiniteProjectiveNormModules`)
and compare these locally normalized maps under restriction and
changes of chart, before descending to the global S6 quotient line.

SOURCE CANDIDATE. No Lean compilation, Lake, CI, or axiom audit.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford

open ArithCoh.DRR ArithCoh.SerreLambda
open ArithCoh.Mumford.FiniteNormSquare

section LocalS6Data

variable {R K B P T : Type*}
  [CommRing R] [IsDomain R] [IsLocalRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing B] [Algebra R B] [Module.Finite R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup T] [Module B T] [Module R T] [IsScalarTower R B T]
  [Module.Invertible B P] [Module.Finite R P]
  [Module.Finite R T] {n : ℕ}

/-- EXACT original local S6-compatible determinant data
of the actual module B, with original generic basis cB. -/
private noncomputable def originalLocalBData
    (cB : Module.Basis (Fin n) K (K ⊗[R] B)) :
    IntegralDeterminantData R K B :=
  IntegralDeterminantData.ofBasis R K B cB

/-- EXACT original local S6-compatible coefficient determinant
data of the true coefficient module P. -/
private noncomputable def originalLocalPData
    (cP : Module.Basis (Fin n) K (K ⊗[R] P)) :
    IntegralDeterminantData R K P :=
  IntegralDeterminantData.ofBasis R K P cP

/-- EXACT original local S6-compatible quotient determinant
data of the true product-section module T. -/
private noncomputable def originalLocalTData
    (cT : Module.Basis (Fin n) K (K ⊗[R] T)) :
    IntegralDeterminantData R K T :=
  IntegralDeterminantData.ofBasis R K T cT

/-- The positive Q2/Q1 map on the actual *integral data lattices*
used by arithmetic S6. Every line and its generic basis are
identical to the original determinant ideal construction; the
normalized map comes from actual multiplication of P with itself.

No comparison map between the determinant lines is an input. -/
noncomputable def localPositiveNormS6Data
    (bB : Module.Basis (Fin n) R B)
    (cB : Module.Basis (Fin n) K (K ⊗[R] B))
    (cP : Module.Basis (Fin n) K (K ⊗[R] P))
    (cT : Module.Basis (Fin n) K (K ⊗[R] T))
    (m : P ⊗[B] P ≃ₗ[B] T) :
    ((originalLocalTData cT).lattice ⊗[R]
      Module.Dual R (originalLocalPData cP).lattice) ≃ₗ[R]
    ((originalLocalPData cP).lattice ⊗[R]
      Module.Dual R (originalLocalBData cB).lattice) := by
  change
    (((originalLocalTData cT).lattice : Submodule R K) ⊗[R]
      Module.Dual R ((originalLocalPData cP).lattice : Submodule R K)) ≃ₗ[R]
    (((originalLocalPData cP).lattice : Submodule R K) ⊗[R]
      Module.Dual R ((originalLocalBData cB).lattice : Submodule R K))
  rw [(originalLocalTData cT).lattice_eq,
      (originalLocalPData cP).lattice_eq,
      (originalLocalBData cB).lattice_eq]
  exact localPositiveNormDeterminantIdeals bB cB cP cT m

/-- The original S6-data-localized positive norm comparison is
independent of the choice of the finite-algebra's integral
basis. Its generic references and the true B-linear
multiplication are held fixed. -/
theorem localPositiveNormS6Data_basis_independent
    (bB bB' : Module.Basis (Fin n) R B)
    (cB : Module.Basis (Fin n) K (K ⊗[R] B))
    (cP : Module.Basis (Fin n) K (K ⊗[R] P))
    (cT : Module.Basis (Fin n) K (K ⊗[R] T))
    (m : P ⊗[B] P ≃ₗ[B] T) :
    localPositiveNormS6Data bB' cB cP cT m =
      localPositiveNormS6Data bB cB cP cT m := by
  unfold localPositiveNormS6Data
  exact localPositiveNormDeterminantIdeals_basis_independent
    bB bB' cB cP cT m

end LocalS6Data

end ArithCoh.Mumford
