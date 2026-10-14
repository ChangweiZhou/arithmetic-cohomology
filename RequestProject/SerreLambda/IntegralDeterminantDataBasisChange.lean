module

public import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore

/-!
# Identity-induced comparison of independently selected determinant data

The two data live on the same actual integral module. Their generic bases
need not have definitionally equal Fin indices. Rank equality is derived
from those bases, then used only to reindex the target basis. The map is
the existing identity-induced integral determinant basis change, transported
through the two literal lattice equality fields.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.SerreLambda
open ArithCoh.DRR

variable {R K M : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup M] [Module R M]

/-- Equal ranks are produced by the two actual generic-fibre bases. -/
theorem integralDeterminantData_rank_eq
    (p q : IntegralDeterminantData R K M) : p.rank = q.rank := by
  have h := (Module.finrank_eq_card_basis p.basis).symm.trans
    (Module.finrank_eq_card_basis q.basis)
  simpa only [Fintype.card_fin] using h

/-- The independently chosen target basis, with only its index transported. -/
def integralDeterminantDataTargetBasis
    (p q : IntegralDeterminantData R K M) :
    Module.Basis (Fin p.rank) K (K ⊗[R] M) :=
  q.basis.reindex (finCongr (integralDeterminantData_rank_eq p q).symm)

/-- Index transport preserves the full determinant lattice literally. -/
theorem integralDeterminantDataTargetBasis_detIdeal
    (p q : IntegralDeterminantData R K M) :
    detIdeal (integralDeterminantDataTargetBasis p q) (canLattice R K M) =
      (q.lattice : Submodule R K) := by
  rw [integralDeterminantDataTargetBasis, detIdeal_reindex, ← q.lattice_eq]

/-- The actual integral identity map expressed between the two retained
integral determinant lattices; no equality of the chosen bases is assumed. -/
def integralDeterminantDataBasisChange
    (p q : IntegralDeterminantData R K M) :
    (p.lattice : Submodule R K) ≃ₗ[R] (q.lattice : Submodule R K) :=
  (LinearEquiv.ofEq (p.lattice : Submodule R K)
    (detIdeal p.basis (canLattice R K M)) p.lattice_eq).trans
      ((integralDeterminantBasisChange p.basis
        (integralDeterminantDataTargetBasis p q) (canLattice R K M)).trans
        (LinearEquiv.ofEq _ _ (integralDeterminantDataTargetBasis_detIdeal p q)))

/-- Exact action on every element, retaining the real change-of-basis scalar. -/
theorem integralDeterminantDataBasisChange_apply
    (p q : IntegralDeterminantData R K M) (x : (p.lattice : Submodule R K)) :
    (integralDeterminantDataBasisChange p q x : K) =
      (integralDeterminantDataTargetBasis p q).det p.basis * (x : K) := by
  simp only [integralDeterminantDataBasisChange, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, integralDeterminantBasisChange_apply]

end ArithCoh.SerreLambda
