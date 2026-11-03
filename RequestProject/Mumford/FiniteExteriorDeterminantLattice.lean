module

public import RequestProject.Mumford.FiniteExteriorBaseChange
public import RequestProject.Mumford.LocalDeterminantCoordinates

/-!
# The actual integral exterior line and the original determinant lattice

For a finite free module, this identifies its top exterior power with the
determinant ideal of its original canonical generic-fibre lattice. The map
is normalized on every wedge, so it is independent of the integral basis
used to construct it. It is the map-level local interface from the finite
norm square to the original S6 determinant-lattice model.

This source is pending a separate focused kernel check.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.Mumford

open ArithCoh.DRR FiniteNormSquare

variable {R K M : Type*} [CommRing R] [IsDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup M] [Module R M] {n : ℕ}

/-- The genuine integral line comparison with the native determinant ideal.
The reference generic basis is retained; the integral basis is auxiliary. -/
def finiteExteriorDeterminantLattice (b : Module.Basis (Fin n) R M)
    (c : Module.Basis (Fin n) K (K ⊗[R] M)) :
    (⋀[R]^n M) ≃ₗ[R] detIdeal c (canLattice R K M) :=
  (detCoordinate b).trans
    ((LinearEquiv.toSpanNonzeroSingleton R K (c.det (b.baseChange K))
      (c.isUnit_det (b.baseChange K)).ne_zero).trans
      (LinearEquiv.ofEq _ _ (detIdeal_canLattice_integralBasis b c).symm))

/-- Exact coordinate formula on the full integral exterior line. -/
theorem finiteExteriorDeterminantLattice_coordinate
    (b : Module.Basis (Fin n) R M)
    (c : Module.Basis (Fin n) K (K ⊗[R] M)) (x : ⋀[R]^n M) :
    (finiteExteriorDeterminantLattice b c x : K) =
      algebraMap R K (detCoordinate b x) * c.det (b.baseChange K) := by
  change detCoordinate b x • c.det (b.baseChange K) = _
  exact Algebra.smul_def _ _

/-- Every wedge is sent to its actual original generic determinant. -/
theorem finiteExteriorDeterminantLattice_wedge
    (b : Module.Basis (Fin n) R M)
    (c : Module.Basis (Fin n) K (K ⊗[R] M)) (v : Fin n → M) :
    (finiteExteriorDeterminantLattice b c (exteriorPower.ιMulti R n v) : K) =
      c.det (fun i => (1 : K) ⊗ₜ[R] v i) := by
  rw [finiteExteriorDeterminantLattice_coordinate, detCoordinate_wedge]
  have h := detCoordinate_change (b.baseChange K) c
    (exteriorPower.ιMulti K n (fun i => (1 : K) ⊗ₜ[R] v i))
  rw [detCoordinate_wedge, detCoordinate_wedge, basis_det_scalarExtension] at h
  exact (mul_comm _ _).trans h.symm

/-- The actual integral comparison does not depend on the chosen local
integral frame, because its formula holds on all exterior generators. -/
theorem finiteExteriorDeterminantLattice_basis_independent
    (b b' : Module.Basis (Fin n) R M)
    (c : Module.Basis (Fin n) K (K ⊗[R] M)) :
    finiteExteriorDeterminantLattice b' c = finiteExteriorDeterminantLattice b c := by
  apply LinearEquiv.toLinearMap_injective
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  apply Subtype.ext
  exact (finiteExteriorDeterminantLattice_wedge b' c v).trans
    (finiteExteriorDeterminantLattice_wedge b c v).symm

end ArithCoh.Mumford
