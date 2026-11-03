module

public import RequestProject.Mumford.DeterminantIdealScalarExtension
public import RequestProject.DRR.Steinitz
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Original determinant-lattice coordinates from a local integral basis

The canonical lattice is the image of the original module under `m ↦ 1 ⊗ m`.
An actual integral basis computes its determinant lattice in every generic
reference basis, with the exact determinant coefficient retained. This
connects local finite norm-square coordinates to the S6 determinant-ideal
model, rather than replacing that model by a chosen abstract line.

This source is pending a separate focused kernel check.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.Mumford

open ArithCoh.DRR

variable {R K M : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup M] [Module R M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The original canonical lattice is spanned by the images of an integral
basis. There is no independent lattice-identification premise. -/
theorem canLattice_eq_span_integralBasis (b : Module.Basis ι R M) :
    canLattice R K M = Submodule.span R (Set.range (b.baseChange K)) := by
  rw [canLattice, LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨m, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, Module.Basis.baseChange_apply K b i⟩
  · rintro ⟨i, rfl⟩
    exact ⟨b i, ⟨i, rfl⟩, (Module.Basis.baseChange_apply K b i).symm⟩

/-- The exact determinant-ideal generator in arbitrary generic coordinates.
This preserves the coefficient needed for normalized integral line maps. -/
theorem detIdeal_canLattice_integralBasis (b : Module.Basis ι R M)
    (c : Module.Basis ι K (K ⊗[R] M)) :
    detIdeal c (canLattice R K M) = Submodule.span R {c.det (b.baseChange K)} := by
  rw [canLattice_eq_span_integralBasis b, detIdeal_span_rankTuple]

/-- In the scalar-extended integral basis, the original determinant lattice
is the unit lattice, with determinant coefficient exactly one. -/
theorem detIdeal_canLattice_baseChangeBasis (b : Module.Basis ι R M) :
    detIdeal (b.baseChange K) (canLattice R K M) = (1 : Submodule R K) := by
  rw [detIdeal_canLattice_integralBasis, Module.Basis.det_self, Submodule.one_eq_span]

end ArithCoh.Mumford
