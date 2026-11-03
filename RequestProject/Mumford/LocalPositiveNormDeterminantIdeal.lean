module

public import RequestProject.Mumford.FiniteNormOriginalRatio
public import RequestProject.Mumford.FiniteExteriorDeterminantLattice
public import RequestProject.Mumford.LocalFiniteNormDeterminantLattice

/-!
# Actual positive finite-norm ratio in ORIGINAL determinant-IDEAL coordinates

This is the map-level bridge between the two earlier local producers:

  (1) FiniteNormOriginalRatio.localOriginalPositiveNormRatio
      on genuine top exterior powers of the ACTUAL multiplication
      target T and coefficient module P;

  (2) FiniteExteriorDeterminantLattice.finiteExteriorDeterminantLattice
      on the ORIGINAL generic-fibre determinant ideals
      detIdeal c (canLattice R K M).

Let R be a local domain, K its fraction field, B finite free of
rank n over R, P an invertible B-module, and let

    m : P tensor_B P ~= T

be the actual B-linear coefficient-section multiplication. Local
semilocal freeness of P is derived by the repository's
`invertible_free_of_finite_local` theorem.

The NEW map is an actual R-linear equivalence

  det_R(T) tensor det_R(P)^dual
        ~= det_R(P) tensor det_R(B)^dual,

where EVERY determinant is the original determinant ideal of the
canonical generic-fibre lattice in a given reference basis. The
two dual directions are forced: eP.dualMap sends the dual of the
original lattice into the dual of the exterior power; the inverse
eB.symm.dualMap sends the exterior dual back to the original
determinant-ideal dual.

All auxiliary integral bases and the finite-algebra basis cancel
at the level of the *same actual line map*. This is stronger than
an identity in Pic(R) or equality of norms. No norm-line map or
Mumford isomorphism is assumed as a hypothesis. The actual
multiplication m is the geometric input, not an arbitrary
comparison of determinant lines.

This is LOCAL. Identification with the original GLOBAL S6 quotient
lattices on E, localization and gluing over Spec O_K remain separate.
Source candidate only: no Lean compilation/axiom audit.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford

open ArithCoh.DRR ArithCoh.Mumford.FiniteNormSquare

section OriginalLocalPositiveRatio

variable {R K B P T : Type*}
  [CommRing R] [IsDomain R] [IsLocalRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing B] [Algebra R B] [Module.Finite R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup T] [Module B T] [Module R T] [IsScalarTower R B T]
  [Module.Invertible B P] {n : ℕ}

/-- The ACTUAL original determinant-ideal positive norm quotient,
with all three auxiliary integral bases still visible.

The generic bases cT,cP,cB are those of the original S6-type
determinant ideal, and are NOT required to be transported bases. -/
def localPositiveNormDeterminantIdealsWithBases
    (bB : Module.Basis (Fin n) R B)
    (bP : Module.Basis (Fin n) R P)
    (bT : Module.Basis (Fin n) R T)
    (cB : Module.Basis (Fin n) K (K ⊗[R] B))
    (cP : Module.Basis (Fin n) K (K ⊗[R] P))
    (cT : Module.Basis (Fin n) K (K ⊗[R] T))
    (m : P ⊗[B] P ≃ₗ[B] T) :
    (detIdeal cT (canLattice R K T) ⊗[R]
       Module.Dual R (detIdeal cP (canLattice R K P))) ≃ₗ[R]
    (detIdeal cP (canLattice R K P) ⊗[R]
       Module.Dual R (detIdeal cB (canLattice R K B))) := by
  let eB := finiteExteriorDeterminantLattice bB cB
  let eP := finiteExteriorDeterminantLattice bP cP
  let eT := finiteExteriorDeterminantLattice bT cT
  haveI : Module.Invertible R (⋀[R]^n P) :=
    Module.Invertible.congr (detCoordinate bP).symm
  haveI : Module.Invertible R (⋀[R]^n B) :=
    Module.Invertible.congr (detCoordinate bB).symm
  exact
    (TensorProduct.congr eT.symm eP.dualMap).trans
      ((localOriginalPositiveNormRatio bB m).trans
        (TensorProduct.congr eP eB.symm.dualMap))

/-- At the original integral determinant-ideal level, changing ANY
auxiliary integral basis, including the finite algebra B-basis,
does not alter the positive norm quotient map. The generic reference
bases are fixed because they encode the original lattice. -/
theorem localPositiveNormDeterminantIdealsWithBases_independent
    (bB bB' : Module.Basis (Fin n) R B)
    (bP bP' : Module.Basis (Fin n) R P)
    (bT bT' : Module.Basis (Fin n) R T)
    (cB : Module.Basis (Fin n) K (K ⊗[R] B))
    (cP : Module.Basis (Fin n) K (K ⊗[R] P))
    (cT : Module.Basis (Fin n) K (K ⊗[R] T))
    (m : P ⊗[B] P ≃ₗ[B] T) :
    localPositiveNormDeterminantIdealsWithBases
       bB' bP' bT' cB cP cT m =
    localPositiveNormDeterminantIdealsWithBases
       bB bP bT cB cP cT m := by
  unfold localPositiveNormDeterminantIdealsWithBases
  rw [finiteExteriorDeterminantLattice_basis_independent bB bB' cB,
      finiteExteriorDeterminantLattice_basis_independent bP bP' cP,
      finiteExteriorDeterminantLattice_basis_independent bT bT' cT,
      localOriginalPositiveNormRatio_basis_independent bB bB' m]

/-- The actual invertible coefficient module P is free over the
finite algebra B over a local ring R.  Therefore ALL integral bases
of P and the true product-section module T can be constructed
from a single basis of B and the genuine multiplication m.

No auxiliary P/T basis is a theorem hypothesis. -/
def localPositiveNormDeterminantIdeals
    (bB : Module.Basis (Fin n) R B)
    (cB : Module.Basis (Fin n) K (K ⊗[R] B))
    (cP : Module.Basis (Fin n) K (K ⊗[R] P))
    (cT : Module.Basis (Fin n) K (K ⊗[R] T))
    (m : P ⊗[B] P ≃ₗ[B] T) :
    (detIdeal cT (canLattice R K T) ⊗[R]
       Module.Dual R (detIdeal cP (canLattice R K P))) ≃ₗ[R]
    (detIdeal cP (canLattice R K P) ⊗[R]
       Module.Dual R (detIdeal cB (canLattice R K B))) := by
  letI : Module.Free B P :=
    invertible_free_of_finite_local (R := R) (B := B) P
  let e : P ≃ₗ[B] B := freeInvertibleFrame (P := P)
  let bP := frameBasis bB e
  let bT := (frameBasis bB (tensorFrame e e)).map
    (m.restrictScalars R)
  exact localPositiveNormDeterminantIdealsWithBases
    bB bP bT cB cP cT m

/-- The constructed original determinant-ideal positive norm map is
independent of the only remaining local auxiliary datum: the
finite flat divisor-algebra basis bB.  Its output is therefore
determined by the actual multiplication of P, its original generic
determinant coordinates, and the original finite algebra B. -/
theorem localPositiveNormDeterminantIdeals_basis_independent
    (bB bB' : Module.Basis (Fin n) R B)
    (cB : Module.Basis (Fin n) K (K ⊗[R] B))
    (cP : Module.Basis (Fin n) K (K ⊗[R] P))
    (cT : Module.Basis (Fin n) K (K ⊗[R] T))
    (m : P ⊗[B] P ≃ₗ[B] T) :
    localPositiveNormDeterminantIdeals bB' cB cP cT m =
      localPositiveNormDeterminantIdeals bB cB cP cT m := by
  unfold localPositiveNormDeterminantIdeals
  exact localPositiveNormDeterminantIdealsWithBases_independent
    _ _ _ _ _ _ cB cP cT m

end OriginalLocalPositiveRatio

end ArithCoh.Mumford
