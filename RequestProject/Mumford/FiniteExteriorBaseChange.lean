module

public import RequestProject.Mumford.FiniteNormSquare
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Integral scalar extension of the actual top exterior power

The top exterior power commutes with scalar extension for a finite free
module. The construction below uses determinant coordinates, then proves
its normalization on every wedge and independence of the auxiliary basis.
This is a prerequisite for comparing the local finite norm squares on
overlaps. It does not assume a determinant-line comparison as input.

This new source is pending its own focused kernel check.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] {n : ℕ}

/-- The determinant of scalar-extended vectors is the scalar extension of
their determinant, over arbitrary commutative rings. -/
theorem basis_det_scalarExtension (b : Module.Basis (Fin n) R M)
    (v : Fin n → M) :
    (b.baseChange S).det (fun i => (1 : S) ⊗ₜ[R] v i) =
      algebraMap R S (b.det v) := by
  classical
  rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  simp [Module.Basis.toMatrix_apply, Algebra.algebraMap_eq_smul_one]

/-- Scalar extension of the original exterior-power line, not a replacement
one-dimensional model. Its auxiliary basis will cancel. -/
def finiteExteriorBaseChange (b : Module.Basis (Fin n) R M) :
    (S ⊗[R] (⋀[R]^n M)) ≃ₗ[S] (⋀[S]^n (S ⊗[R] M)) :=
  (LinearEquiv.baseChange R S _ _ (detCoordinate b)).trans
    ((TensorProduct.AlgebraTensorModule.rid R S S).trans
      (detCoordinate (b.baseChange S)).symm)

theorem finiteExteriorBaseChange_coordinate (b : Module.Basis (Fin n) R M)
    (s : S) (x : ⋀[R]^n M) :
    detCoordinate (b.baseChange S) (finiteExteriorBaseChange b (s ⊗ₜ[R] x)) =
      s * algebraMap R S (detCoordinate b x) := by
  simp only [finiteExteriorBaseChange, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rw [LinearEquiv.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul,
    Algebra.smul_def, mul_comm]

/-- The actual base-change map sends each wedge to the wedge of the
scalar-extended vectors, with its coefficient unchanged. -/
theorem finiteExteriorBaseChange_tmul_wedge (b : Module.Basis (Fin n) R M)
    (s : S) (v : Fin n → M) :
    finiteExteriorBaseChange b (s ⊗ₜ[R] exteriorPower.ιMulti R n v) =
      s • exteriorPower.ιMulti S n (fun i => (1 : S) ⊗ₜ[R] v i) := by
  apply (detCoordinate (b.baseChange S)).injective
  rw [finiteExteriorBaseChange_coordinate, LinearEquiv.map_smul,
    detCoordinate_wedge, detCoordinate_wedge, basis_det_scalarExtension]
  rfl

/-- Equality of the actual scalar-extension equivalences for any two
finite bases, rather than equality only of their Picard classes. -/
theorem finiteExteriorBaseChange_basis_independent
    (b b' : Module.Basis (Fin n) R M) :
    finiteExteriorBaseChange (S := S) b' = finiteExteriorBaseChange b := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro s x
  change finiteExteriorBaseChange b' (s ⊗ₜ[R] x) =
    finiteExteriorBaseChange b (s ⊗ₜ[R] x)
  have hx : x = detCoordinate b x • detVector b :=
    ((detCoordinate b).symm_apply_apply x).symm
  rw [hx]
  simp only [TensorProduct.tmul_smul]
  change finiteExteriorBaseChange b'
      ((detCoordinate b x • s) ⊗ₜ[R] exteriorPower.ιMulti R n b) =
    finiteExteriorBaseChange b
      ((detCoordinate b x • s) ⊗ₜ[R] exteriorPower.ιMulti R n b)
  rw [finiteExteriorBaseChange_tmul_wedge, finiteExteriorBaseChange_tmul_wedge]

end ArithCoh.Mumford.FiniteNormSquare
