module

public import RequestProject.Archimedean.WentworthPlumbingFiniteFredholmSewing
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

set_option autoImplicit false

/-!
# Finite presentation independence on the original Haar Hilbert space

UNCOMPILED CANDIDATE. The proof restricts both actual finite rank-one sums to
the finite-dimensional span of their range vectors. Mathlib's rectangular
Weinstein-Aronszajn identity identifies each original pairing determinant
with the determinant of that same restricted operator. The full Haar Hilbert
space is never assumed finite-dimensional.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam
open ArithCoh.Archimedean.WentworthCircle

private def finiteSynthesisIn {ι : Type*} [Fintype ι]
    (S : Submodule ℂ H) (u : ι → H) (hu : ∀ i, u i ∈ S) :
    (ι → ℂ) →ₗ[ℂ] S :=
  (Pi.basisFun ℂ ι).constr ℂ (fun i => ⟨u i, hu i⟩)

private def finiteAnalysisIn {ι : Type*}
    (S : Submodule ℂ H) (v : ι → H) : S →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi (fun i => (innerSL ℂ (v i)).toLinearMap.comp S.subtype)

private theorem finiteSynthesisIn_apply {ι : Type*} [Fintype ι]
    (S : Submodule ℂ H) (u : ι → H) (hu : ∀ i, u i ∈ S) (c : ι → ℂ) :
    ((finiteSynthesisIn S u hu c : S) : H) = ∑ i, c i • u i := by
  classical
  simp [finiteSynthesisIn, Module.Basis.constr_apply_fintype,
    Module.Basis.equivFun_apply, Pi.basisFun_repr]

private theorem finiteAnalysisIn_apply {ι : Type*}
    (S : Submodule ℂ H) (v : ι → H) (x : S) (i : ι) :
    finiteAnalysisIn S v x i = inner ℂ (v i) (x : H) := rfl

private theorem finite_det_comp_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (A : (ι → ℂ) →ₗ[ℂ] S) (B : S →ₗ[ℂ] (ι → ℂ)) :
    LinearMap.det (LinearMap.id + B.comp A) =
      LinearMap.det (LinearMap.id + A.comp B) := by
  let e := Pi.basisFun ℂ ι
  let b := Module.finBasis ℂ S
  rw [← LinearMap.det_toMatrix e, ← LinearMap.det_toMatrix b]
  simp only [map_add, LinearMap.toMatrix_id]
  rw [LinearMap.toMatrix_comp e b e B A, LinearMap.toMatrix_comp b e b A B]
  exact Matrix.det_one_add_mul_comm
    (LinearMap.toMatrix b e B) (LinearMap.toMatrix e b A)

private theorem finite_pairing_det_eq_restricted {ι : Type*}
    [Fintype ι] [DecidableEq ι] (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (u v : ι → H) (hu : ∀ i, u i ∈ S) :
    Matrix.det (fun i j => (if i = j then (1 : ℂ) else 0) + inner ℂ (v i) (u j)) =
      LinearMap.det (LinearMap.id + (finiteSynthesisIn S u hu).comp
        (finiteAnalysisIn S v)) := by
  let e := Pi.basisFun ℂ ι
  have hmat : (fun i j => (if i = j then (1 : ℂ) else 0) + inner ℂ (v i) (u j)) =
      LinearMap.toMatrix e e (LinearMap.id +
        (finiteAnalysisIn S v).comp (finiteSynthesisIn S u hu)) := by
    ext i j
    simp [LinearMap.toMatrix_apply, e, Pi.basisFun_repr,
      finiteSynthesisIn, finiteAnalysisIn, Module.Basis.constr_basis,
      Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, inner_smul_right, eq_comm]
  rw [hmat, LinearMap.det_toMatrix]
  exact finite_det_comp_swap S (finiteSynthesisIn S u hu) (finiteAnalysisIn S v)

/-- Equality of the actual finite rank-one operators implies equality of their
literal finite pairing determinants, even with different index sets. -/
theorem haar_finite_pairing_det_eq_of_rankOne_sum_eq
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (u v : ι → H) (u' v' : κ → H)
    (hop : (∑ i, InnerProductSpace.rankOne ℂ (u i) (v i)) =
      ∑ j, InnerProductSpace.rankOne ℂ (u' j) (v' j)) :
    Matrix.det (fun i j => (if i = j then (1 : ℂ) else 0) + inner ℂ (v i) (u j)) =
      Matrix.det (fun i j => (if i = j then (1 : ℂ) else 0) + inner ℂ (v' i) (u' j)) := by
  classical
  let S : Submodule ℂ H := Submodule.span ℂ (Set.range u ∪ Set.range u')
  letI : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range u).union (Set.finite_range u'))
  have hu : ∀ i, u i ∈ S := fun i =>
    Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hu' : ∀ i, u' i ∈ S := fun i =>
    Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  have hmaps : (finiteSynthesisIn S u hu).comp (finiteAnalysisIn S v) =
      (finiteSynthesisIn S u' hu').comp (finiteAnalysisIn S v') := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((finiteSynthesisIn S u hu (finiteAnalysisIn S v x) : S) : H) =
      ((finiteSynthesisIn S u' hu' (finiteAnalysisIn S v' x) : S) : H)
    rw [finiteSynthesisIn_apply, finiteSynthesisIn_apply]
    simp only [finiteAnalysisIn_apply]
    simpa only [ContinuousLinearMap.sum_apply, InnerProductSpace.rankOne_apply] using
      congrArg (fun f : H →L[ℂ] H => f (x : H)) hop
  rw [finite_pairing_det_eq_restricted S u v hu,
    finite_pairing_det_eq_restricted S u' v' hu', hmaps]

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
