module

public import RequestProject.Mumford.OriginalS6SemilinearBasisCore
public import RequestProject.SerreLambda.IntegralDeterminantLineMaps
public import RequestProject.Mumford.FiniteExteriorBaseChange

/-! Actual determinant transition for coherent semilinearly transported bases.
The compatibility is the coefficient-module square, not a determinant equality.
Original curve-specific adapters are outside this narrow core. -/

@[expose] public section
noncomputable section

open ArithCoh.SerreLambda
open ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

section SemilinearTwoBasisTransition

variable {F K V W Z : Type*}
  [Field F] [Field K]
  [AddCommGroup V] [Module F V] [Module K V]
  [AddCommGroup W] [Module F W] [Module K W]
  [AddCommGroup Z] [Module K Z]
  {n : ℕ}

variable (sigma : F ≃+* K)
  (hV : ∀ (x : F) (z : V), sigma x • z = x • z)
  (hW : ∀ (x : F) (z : W), sigma x • z = x • z)

/-- EXACT arbitrary two-space determinant transition under the
specified semilinear FIELD equivalence and ACTUAL coherent
generic identifications to the SAME original K-vector space.

The compatibility assumptions are about the independent
coefficient-module maps, NOT about determinant ideals,
norm lines, or the desired scalar equality. -/
theorem semilinearTwoBasisTransition
    (b : Module.Basis (Fin n) F V)
    (c : Module.Basis (Fin n) F W)
    (u : V ≃ₗ[F] W)
    (uK : V ≃ₗ[K] W)
    (hu : ∀ z : V, uK z = u z)
    (eV : V ≃ₗ[K] Z)
    (eW : W ≃ₗ[K] Z)
    (he : eV = uK.trans eW) :
    determinantScalar
      ((b.mapCoeffs sigma hV).map eV)
      ((c.mapCoeffs sigma hW).map eW)
      (LinearEquiv.refl K Z) =
        sigma (determinantScalar b c u) := by
  have hvec :
      (fun i : Fin n => eV (b i)) =
      (fun i : Fin n => eW (u (b i))) := by
    funext i
    rw [he]
    simp only [LinearEquiv.trans_apply, hu]
  change
    ((c.mapCoeffs sigma hW).map eW).det
      (fun i => eV ((b.mapCoeffs sigma hV) i)) =
      sigma (c.det (fun i => u (b i)))
  simp only [Module.Basis.mapCoeffs_apply]
  rw [hvec]
  rw [Module.Basis.det_map]
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    semilinearBasis_det sigma hW c (fun i => u (b i))

end SemilinearTwoBasisTransition

section GenuineScalarExtensionOfBasisTransition

variable {R F N N' : Type*}
  [CommRing R] [CommRing F] [Algebra R F]
  [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module R N']
  {n : ℕ}

/-- The determinant of the ACTUAL scalar-extended
local coefficient change is the scalar extension of
its R-determinant, with no coordinate scalar inserted.

This is a direct application of the repository's
`basis_det_scalarExtension` and the native
`LinearEquiv.baseChange_tmul`. -/
theorem basisTransition_scalarExtension
    (b : Module.Basis (Fin n) R N)
    (c : Module.Basis (Fin n) R N')
    (u : N ≃ₗ[R] N') :
    ((c.baseChange F).det
      (fun i => (LinearEquiv.baseChange R F _ _ u)
        ((b.baseChange F) i))) =
      algebraMap R F (c.det (fun i => u (b i))) := by
  have hvec :
      (fun i : Fin n =>
        (LinearEquiv.baseChange R F _ _ u)
          ((b.baseChange F) i)) =
      (fun i : Fin n => (1 : F) ⊗ₜ[R] u (b i)) := by
    funext i
    simp only [Module.Basis.baseChange_apply,
      LinearEquiv.baseChange_tmul]
  rw [hvec]
  exact basis_det_scalarExtension c (fun i => u (b i))

end GenuineScalarExtensionOfBasisTransition

end ArithCoh.Mumford.OriginalS6Divisor
