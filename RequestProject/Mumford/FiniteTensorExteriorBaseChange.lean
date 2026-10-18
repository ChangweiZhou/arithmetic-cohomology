module

public import RequestProject.Mumford.FiniteExteriorBaseChange

/-!
# Scalar extension of the actual tensor product of determinant lines

The map is the genuine tensor distributivity isomorphism followed by the
two normalized exterior base-change maps. Its formula retains the scalar
on every pair of wedges, and both auxiliary integral bases cancel.
This supplies the source and target line transports for the finite norm
square localization diagram.

This source is pending a focused kernel check.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {n m : ℕ}

/-- Scalar extension of the actual tensor product of exterior lines. -/
def finiteTensorExteriorBaseChange
    (b : Module.Basis (Fin n) R M) (c : Module.Basis (Fin m) R N) :
    (S ⊗[R] ((⋀[R]^n M) ⊗[R] (⋀[R]^m N))) ≃ₗ[S]
      ((⋀[S]^n (S ⊗[R] M)) ⊗[S] (⋀[S]^m (S ⊗[R] N))) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange R S _ _).trans
    (TensorProduct.congr (finiteExteriorBaseChange b) (finiteExteriorBaseChange c))

/-- Exact normalization on every decomposable tensor of exterior vectors. -/
@[simp] theorem finiteTensorExteriorBaseChange_tmul
    (b : Module.Basis (Fin n) R M) (c : Module.Basis (Fin m) R N)
    (s : S) (x : ⋀[R]^n M) (y : ⋀[R]^m N) :
    finiteTensorExteriorBaseChange b c (s ⊗ₜ[R] (x ⊗ₜ[R] y)) =
      finiteExteriorBaseChange b (s ⊗ₜ[R] x) ⊗ₜ[S]
        finiteExteriorBaseChange c ((1 : S) ⊗ₜ[R] y) := rfl

/-- The scalar and both actual wedge generators are preserved. -/
theorem finiteTensorExteriorBaseChange_tmul_wedge
    (b : Module.Basis (Fin n) R M) (c : Module.Basis (Fin m) R N)
    (s : S) (v : Fin n → M) (w : Fin m → N) :
    finiteTensorExteriorBaseChange b c
        (s ⊗ₜ[R] (exteriorPower.ιMulti R n v ⊗ₜ[R] exteriorPower.ιMulti R m w)) =
      (s • exteriorPower.ιMulti S n (fun i => (1 : S) ⊗ₜ[R] v i)) ⊗ₜ[S]
        exteriorPower.ιMulti S m (fun j => (1 : S) ⊗ₜ[R] w j) := by
  rw [finiteTensorExteriorBaseChange_tmul, finiteExteriorBaseChange_tmul_wedge,
    finiteExteriorBaseChange_tmul_wedge, one_smul]

/-- Equality of the maps for arbitrary changes of both integral bases. -/
theorem finiteTensorExteriorBaseChange_basis_independent
    (b b' : Module.Basis (Fin n) R M) (c c' : Module.Basis (Fin m) R N) :
    finiteTensorExteriorBaseChange (S := S) b' c' =
      finiteTensorExteriorBaseChange b c := by
  unfold finiteTensorExteriorBaseChange
  rw [finiteExteriorBaseChange_basis_independent b b',
    finiteExteriorBaseChange_basis_independent c c']

end ArithCoh.Mumford.FiniteNormSquare
