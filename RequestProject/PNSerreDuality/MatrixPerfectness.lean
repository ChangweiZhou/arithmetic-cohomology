module
public import Mathlib.LinearAlgebra.Dual.Basis
/-! Perfectness from an explicit Kronecker matrix, without rank comparison. -/
@[expose] public section
noncomputable section
namespace ArithCoh.PNSerre
variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] [Fintype ι] [DecidableEq ι]
/-- The equivalence specified by two explicit dual bases. -/
def dualBasisEquivalence (bM : Module.Basis ι R M) (bN : Module.Basis ι R N) :
    N ≃ₗ[R] Module.Dual R M :=
  bN.repr.trans bM.dualBasis.repr.symm
/-- The actual pairing, not merely a dimension equality, induces this equivalence. -/
theorem dualBasisEquivalence_eq_pairing (bM : Module.Basis ι R M) (bN : Module.Basis ι R N)
    (B : M →ₗ[R] N →ₗ[R] R)
    (h : ∀ i j, B (bM i) (bN j) = if i = j then 1 else 0) :
    (dualBasisEquivalence bM bN).toLinearMap = B.flip := by
  apply bN.ext
  intro j
  apply bM.ext
  intro i
  simpa [dualBasisEquivalence, Module.Basis.dualBasis_apply_self, Finsupp.single_apply] using (h i j).symm
end ArithCoh.PNSerre
