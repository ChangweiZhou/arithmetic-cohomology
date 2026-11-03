module

public import RequestProject.Mumford.LocalFiniteNormSquare
public import RequestProject.Mumford.FiniteExteriorDeterminantLattice

/-!
# The local finite norm square on the original determinant lattices

This transports the actual finite norm square to the determinant ideals of
the original canonical generic-fibre lattices. It retains the generic
reference bases used by the S6 model and proves independence of every
auxiliary integral basis. For invertible coefficient modules over a finite
algebra over a local base, those integral bases are constructed internally.

Global localization descent and attachment to the original geometric H0
modules are subsequent steps. This source is pending a focused kernel check.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.Mumford

open ArithCoh.DRR FiniteNormSquare

variable {R K B P Q : Type*}
  [CommRing R] [IsDomain R] [IsLocalRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing B] [Algebra R B] [Module.Finite R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup Q] [Module B Q] [Module R Q] [IsScalarTower R B Q]
  [Module.Invertible B P] [Module.Invertible B Q]
  {n : ℕ}

/-- The actual integral norm map in the original determinant-ideal model.
The auxiliary integral bases will be removed by the next theorem. -/
def localFiniteNormLatticeWithBases
    (bB : Module.Basis (Fin n) R B)
    (bPQ : Module.Basis (Fin n) R (P ⊗[B] Q))
    (bP : Module.Basis (Fin n) R P) (bQ : Module.Basis (Fin n) R Q)
    (cB : Module.Basis (Fin n) K (K ⊗[R] B))
    (cPQ : Module.Basis (Fin n) K (K ⊗[R] (P ⊗[B] Q)))
    (cP : Module.Basis (Fin n) K (K ⊗[R] P))
    (cQ : Module.Basis (Fin n) K (K ⊗[R] Q)) :
    (detIdeal cPQ (canLattice R K (P ⊗[B] Q)) ⊗[R]
      detIdeal cB (canLattice R K B)) ≃ₗ[R]
    (detIdeal cP (canLattice R K P) ⊗[R]
      detIdeal cQ (canLattice R K Q)) :=
  (TensorProduct.congr (finiteExteriorDeterminantLattice bPQ cPQ).symm
    (finiteExteriorDeterminantLattice bB cB).symm).trans
      ((localFiniteNormSquare (P := P) (Q := Q) bB).trans
        (TensorProduct.congr (finiteExteriorDeterminantLattice bP cP)
          (finiteExteriorDeterminantLattice bQ cQ)))

/-- Every integral basis cancels from the actual native norm map. This is
equality of linear equivalences, rather than equality of Picard classes. -/
theorem localFiniteNormLatticeWithBases_independent
    (bB bB' : Module.Basis (Fin n) R B)
    (bPQ bPQ' : Module.Basis (Fin n) R (P ⊗[B] Q))
    (bP bP' : Module.Basis (Fin n) R P) (bQ bQ' : Module.Basis (Fin n) R Q)
    (cB : Module.Basis (Fin n) K (K ⊗[R] B))
    (cPQ : Module.Basis (Fin n) K (K ⊗[R] (P ⊗[B] Q)))
    (cP : Module.Basis (Fin n) K (K ⊗[R] P))
    (cQ : Module.Basis (Fin n) K (K ⊗[R] Q)) :
    localFiniteNormLatticeWithBases bB' bPQ' bP' bQ' cB cPQ cP cQ =
      localFiniteNormLatticeWithBases bB bPQ bP bQ cB cPQ cP cQ := by
  unfold localFiniteNormLatticeWithBases
  rw [finiteExteriorDeterminantLattice_basis_independent bPQ bPQ' cPQ,
    finiteExteriorDeterminantLattice_basis_independent bB bB' cB,
    finiteExteriorDeterminantLattice_basis_independent bP bP' cP,
    finiteExteriorDeterminantLattice_basis_independent bQ bQ' cQ,
    localFiniteNormSquare_basis_independent bB bB']

/-- The native integral norm square for actual invertible coefficient
modules. Their local frames and integral bases are conclusions of finite
local geometry, rather than additional hypotheses. -/
def localFiniteNormDeterminantLattice
    (bB : Module.Basis (Fin n) R B)
    (cB : Module.Basis (Fin n) K (K ⊗[R] B))
    (cPQ : Module.Basis (Fin n) K (K ⊗[R] (P ⊗[B] Q)))
    (cP : Module.Basis (Fin n) K (K ⊗[R] P))
    (cQ : Module.Basis (Fin n) K (K ⊗[R] Q)) :
    (detIdeal cPQ (canLattice R K (P ⊗[B] Q)) ⊗[R]
      detIdeal cB (canLattice R K B)) ≃ₗ[R]
    (detIdeal cP (canLattice R K P) ⊗[R]
      detIdeal cQ (canLattice R K Q)) := by
  letI : Module.Free B P := invertible_free_of_finite_local (R := R) (B := B) P
  letI : Module.Free B Q := invertible_free_of_finite_local (R := R) (B := B) Q
  let e := freeInvertibleFrame (B := B) (P := P)
  let f := freeInvertibleFrame (B := B) (P := Q)
  exact localFiniteNormLatticeWithBases bB (frameBasis bB (tensorFrame e f))
    (frameBasis bB e) (frameBasis bB f) cB cPQ cP cQ

/-- Equality with the native construction for every integral basis. -/
theorem localFiniteNormDeterminantLattice_eq
    (bB : Module.Basis (Fin n) R B)
    (bPQ : Module.Basis (Fin n) R (P ⊗[B] Q))
    (bP : Module.Basis (Fin n) R P) (bQ : Module.Basis (Fin n) R Q)
    (cB : Module.Basis (Fin n) K (K ⊗[R] B))
    (cPQ : Module.Basis (Fin n) K (K ⊗[R] (P ⊗[B] Q)))
    (cP : Module.Basis (Fin n) K (K ⊗[R] P))
    (cQ : Module.Basis (Fin n) K (K ⊗[R] Q)) :
    localFiniteNormDeterminantLattice bB cB cPQ cP cQ =
      localFiniteNormLatticeWithBases bB bPQ bP bQ cB cPQ cP cQ := by
  unfold localFiniteNormDeterminantLattice
  exact localFiniteNormLatticeWithBases_independent _ _ _ _ _ _ _ _ _ _ _ _

/-- The auxiliary basis of the finite algebra also cancels from the
canonical native map. The generic reference bases are kept fixed. -/
theorem localFiniteNormDeterminantLattice_basis_independent
    (bB bB' : Module.Basis (Fin n) R B)
    (cB : Module.Basis (Fin n) K (K ⊗[R] B))
    (cPQ : Module.Basis (Fin n) K (K ⊗[R] (P ⊗[B] Q)))
    (cP : Module.Basis (Fin n) K (K ⊗[R] P))
    (cQ : Module.Basis (Fin n) K (K ⊗[R] Q)) :
    localFiniteNormDeterminantLattice bB' cB cPQ cP cQ =
      localFiniteNormDeterminantLattice bB cB cPQ cP cQ := by
  unfold localFiniteNormDeterminantLattice
  exact localFiniteNormLatticeWithBases_independent _ _ _ _ _ _ _ _ _ _ _ _

/-- For an actual finite flat algebra over the local base, the finite
algebra basis is derived as well. Only the native S6 generic reference
coordinates are retained in the resulting determinant-ideal types. -/
def localFiniteFlatNormDeterminantLattice [Module.Flat R B]
    (cB : Module.Basis (Fin (Module.finrank R B)) K (K ⊗[R] B))
    (cPQ : Module.Basis (Fin (Module.finrank R B)) K (K ⊗[R] (P ⊗[B] Q)))
    (cP : Module.Basis (Fin (Module.finrank R B)) K (K ⊗[R] P))
    (cQ : Module.Basis (Fin (Module.finrank R B)) K (K ⊗[R] Q)) :
    (detIdeal cPQ (canLattice R K (P ⊗[B] Q)) ⊗[R]
      detIdeal cB (canLattice R K B)) ≃ₗ[R]
    (detIdeal cP (canLattice R K P) ⊗[R]
      detIdeal cQ (canLattice R K Q)) := by
  letI : Module.Free R B := Module.free_of_flat_of_isLocalRing
  exact localFiniteNormDeterminantLattice (Module.finBasis R B) cB cPQ cP cQ

end ArithCoh.Mumford
