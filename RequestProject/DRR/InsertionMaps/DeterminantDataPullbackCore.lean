module

public import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore

/-!
# Determinant data pulled back along actual integral module equivalences

The generic basis is transported along the actual integral equivalence. Its
canonical integral lattice is transported by base change, so the resulting
determinant lattice agrees literally with the target determinant lattice.
No scalar is chosen from a Picard-class equality.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.SerreLambda.IntegralDeterminantData
open ArithCoh.DRR

variable {R K A B : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Pull back only the generic coordinates; actual integral determinant
lattices agree by the canonical lattice transport theorem. -/
def pullback (p : IntegralDeterminantData R K B) (e : A ≃ₗ[R] B) :
    IntegralDeterminantData R K A where
  rank := p.rank
  basis := p.basis.map (baseChangeEquiv (K := K) e.symm)
  lattice := p.lattice
  lattice_eq := by
    rw [p.lattice_eq, ← canLattice_map_baseChangeEquiv (K := K) e.symm]
    exact (detIdeal_map_basis p.basis (baseChangeEquiv (K := K) e.symm)
      (canLattice R K B)).symm

@[simp] theorem pullback_lattice (p : IntegralDeterminantData R K B) (e : A ≃ₗ[R] B) :
    (p.pullback e).lattice = p.lattice := rfl

@[simp] theorem pullback_rank (p : IntegralDeterminantData R K B) (e : A ≃ₗ[R] B) :
    (p.pullback e).rank = p.rank := rfl

end ArithCoh.SerreLambda.IntegralDeterminantData
