module

public import RequestProject.Mumford.OriginalS6SemilinearReferenceDeterminant
public import RequestProject.Mumford.FiniteNormSquareFrameTransitionScalar
public import RequestProject.SerreLambda.IntegralDeterminantLineMaps

/-!
# H12: semilinear determinant of TWO ACTUAL local bases in one S6 space

The G1.9 atlas defect is now controlled by two genuine scalar systems:
* c_geom over R_v, obtained by applying detCoordinate to the
  ACTUAL B_v/P_v/T_v exterior atlas change (H11);
* c_S6 over K, obtained from determinantScalar of the actual
  F_v-bases transported to the ORIGINAL S6 H0 generic spaces.

The missing calculation is NOT a Picard-class comparison.
Given a real field equivalence sigma:F~=K, a genuine F-linear
coefficient change u:V~=W, its K-linear version uK under
the transported scalar actions, and two actual K-linear
maps eV,eW to one unchanged original generic space Z
that make the square COMMUTE,

           V  --uK--> W
           |          |
          eV         eW
           v          v
           Z --id-->  Z,

we prove that the precise K-determinant transition of
the same two bases is sigma of the F-determinant transition:

 detScalar(b^K,c^K,id_Z) = sigma(detScalar(b,c,u)).

The source bases b,c are TRUE F-bases; b^K,c^K are obtained
only by native `Module.Basis.mapCoeffs sigma` followed by
the actual K-linear identifications eV,eW. This proof
uses `semilinearBasis_det` from the PREVIOUS G1.8 module
and `Module.Basis.det_map`; no determinant scalar is
given as a separate theorem input.

A second theorem specializes the field determinant transition
of actual localized R_v bases to the native R_v scalar
using the already-proved `basis_det_scalarExtension`.
This is the exact F_v→K piece necessary to identify
c_geom with the fixed-S6 scalar.

Still separate is producing the commuting original-S6
H0 identification for arbitrary independent omega atlases
and matching the original Fin-index reindexing sign.
No claim of full atlas independence or global DRR here.

SOURCE ONLY — uncompiled Lean candidate, no Lake/CI/axiom audit.
-/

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
  exact semilinearBasis_det sigma hW c (fun i => u (b i))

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
