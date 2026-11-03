module

public import RequestProject.Arith.TwoTermQuasiIsoCore

/-! Original full-cokernel H1 vanishing on the actual supported smart truncations.
Verification status is recorded by source-bound receipts under verification/.
Finite-model normalization and signed determinant coherence remain separate. -/

@[expose] public section
noncomputable section
namespace ArithCoh.DRR.AcyclicModel
variable {R : Type*} [CommRing R]
  {P0 P1 : Type*} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1] (d : P0 →ₗ[R] P1)
theorem surjective_of_H1_subsingleton [Subsingleton (TwoTermH1 d)] :
    Function.Surjective d := by
  intro y
  exact (Submodule.Quotient.mk_eq_zero _).mp
    (Subsingleton.elim (Submodule.Quotient.mk y : TwoTermH1 d) 0)

end ArithCoh.DRR.AcyclicModel
