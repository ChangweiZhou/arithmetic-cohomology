module

public import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# DRR R31 — field determinant of an actual square-zero endomorphism

The original R30 integral total-Cartier quotient correction
S : H0_S6(Q_EF) →ₗ[O_K] H0_S6(Q_EF)
satisfies S ∘ S = 0.

This file proves the general FINITE-DIMENSIONAL FIELD lemma:
    det(id + s) = 1  whenever s ∘ s = 0.

Crucially the proof does NOT require an algebraically closed field,
choose Jordan normal form, use trace zero as a false substitute, or
assume a basis adapted to im(s) is integral.

Let I = range(s), let
    incl : I →ₗ[K] V,
    core : V →ₗ[K] I, core(v)=s(v).
Then incl ∘ core = s, while core ∘ incl = 0 by s²=0.
With actual K-bases of V and I the pinned Mathlib
`Matrix.det_one_add_mul_comm` (Sylvester / Weinstein–Aronszajn)
immediately gives

    det(1+incl*core) = det(1+core*incl) = det(1) = 1.

Unlike a proof that picks bases of all raw Cech modules, this lemma
is safely applied ONLY after passing to the finite-dimensional
fraction-field generic fibre of the already known finite-projective
O_K total quotient H0.

R31's remaining bridge is to transport this field determinant-one
identity through the ACTUAL `IntegralDeterminantData.basis`
and `determinantScalar` coordinates, then to the full
O_K determinant lattice. Source only; NO Lean build or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open scoped Matrix

namespace ArithCoh.SerreLambda

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Genuine FIELD determinant one for ANY square-zero endomorphism,
proved via the pinned rectangular Sylvester determinant identity
and the ACTUAL image factorization (rather than a diagonalizability
assumption, which is false for nonzero nilpotents). -/
theorem squareZero_det_one_add (s : V →ₗ[K] V)
    (hs : s.comp s = 0) :
    (LinearMap.id + s).det = 1 := by
  let I := LinearMap.range s
  let inc : I →ₗ[K] V := I.subtype
  let core : V →ₗ[K] I :=
    s.codRestrict I (fun x => LinearMap.mem_range_self s x)
  have h_inc_core : inc.comp core = s := by
    apply LinearMap.ext
    intro x
    rfl
  have h_core_inc : core.comp inc = 0 := by
    apply LinearMap.ext
    rintro ⟨x, hx⟩
    apply Subtype.ext
    rcases hx with ⟨y, rfl⟩
    exact LinearMap.congr_fun hs y
  let bv := Module.finBasis K V
  let bi := Module.finBasis K I
  let a := LinearMap.toMatrix bi bv inc
  let b := LinearMap.toMatrix bv bi core
  have hab : a * b = LinearMap.toMatrix bv bv s := by
    calc
      a * b = LinearMap.toMatrix bv bv (inc.comp core) :=
        (LinearMap.toMatrix_comp bv bi bv inc core).symm
      _ = LinearMap.toMatrix bv bv s := by rw [h_inc_core]
  have hba : b * a = 0 := by
    calc
      b * a = LinearMap.toMatrix bi bi (core.comp inc) :=
        (LinearMap.toMatrix_comp bi bv bi core inc).symm
      _ = 0 := by rw [h_core_inc]; simp
  have hmat : LinearMap.toMatrix bv bv (LinearMap.id + s) = 1 + a * b := by
    calc
      _ = LinearMap.toMatrix bv bv LinearMap.id +
            LinearMap.toMatrix bv bv s := by
            exact map_add (LinearMap.toMatrix bv bv) _ _
      _ = 1 + a * b := by rw [LinearMap.toMatrix_id, ← hab]
  calc
    (LinearMap.id + s).det =
        (LinearMap.toMatrix bv bv (LinearMap.id + s)).det :=
      (LinearMap.det_toMatrix bv _).symm
    _ = (1 + a * b).det := by rw [hmat]
    _ = (1 + b * a).det := Matrix.det_one_add_mul_comm a b
    _ = 1 := by rw [hba]; simp

end ArithCoh.SerreLambda
