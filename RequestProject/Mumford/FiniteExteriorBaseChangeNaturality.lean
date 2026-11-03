module

public import RequestProject.Mumford.FiniteExteriorBaseChange

/-!
# Naturality of the actual exterior scalar-extension comparison

The normalized exterior base-change equivalence commutes with the actual
exterior map of a module isomorphism. The codomain basis need not be the
image of the domain basis. This is a map-level coherence input to comparing
local finite norm squares on overlaps.

The norm-square localization diagram and global descent are further steps.
This source is pending a focused kernel check.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {n : ℕ}

/-- The scalar-extension map and the induced exterior map commute for
the transported integral basis, as equality of actual equivalences. -/
theorem finiteExteriorBaseChange_natural_mappedBasis
    (b : Module.Basis (Fin n) R M) (u : M ≃ₗ[R] N) :
    (LinearEquiv.baseChange R S _ _ (exteriorMapEquiv n u)).trans
        (finiteExteriorBaseChange (b.map u)) =
      (finiteExteriorBaseChange b).trans
        (exteriorMapEquiv n (LinearEquiv.baseChange R S _ _ u)) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro s x
  have hx : x = detCoordinate b x • detVector b :=
    ((detCoordinate b).symm_apply_apply x).symm
  change (finiteExteriorBaseChange (b.map u))
      (LinearEquiv.baseChange R S _ _ (exteriorMapEquiv n u) (s ⊗ₜ[R] x)) =
    exteriorMapEquiv n (LinearEquiv.baseChange R S _ _ u)
      (finiteExteriorBaseChange b (s ⊗ₜ[R] x))
  rw [hx, TensorProduct.tmul_smul]
  change (finiteExteriorBaseChange (b.map u))
      (LinearEquiv.baseChange R S _ _ (exteriorMapEquiv n u)
        ((detCoordinate b x • s) ⊗ₜ[R] detVector b)) =
    exteriorMapEquiv n (LinearEquiv.baseChange R S _ _ u)
      (finiteExteriorBaseChange b
        ((detCoordinate b x • s) ⊗ₜ[R] detVector b))
  rw [LinearEquiv.baseChange_tmul, exteriorMapEquiv_detVector]
  simp only [detVector, finiteExteriorBaseChange_tmul_wedge,
    LinearEquiv.map_smul, exteriorMapEquiv_wedge,
    LinearEquiv.baseChange_tmul, Module.Basis.map_apply]

/-- Naturality with independently chosen finite integral bases. No
compatibility of those bases or of determinant coordinates is assumed. -/
theorem finiteExteriorBaseChange_natural
    (b : Module.Basis (Fin n) R M) (c : Module.Basis (Fin n) R N)
    (u : M ≃ₗ[R] N) :
    (LinearEquiv.baseChange R S _ _ (exteriorMapEquiv n u)).trans
        (finiteExteriorBaseChange c) =
      (finiteExteriorBaseChange b).trans
        (exteriorMapEquiv n (LinearEquiv.baseChange R S _ _ u)) := by
  rw [finiteExteriorBaseChange_basis_independent (b.map u) c]
  exact finiteExteriorBaseChange_natural_mappedBasis b u

end ArithCoh.Mumford.FiniteNormSquare
