module

public import RequestProject.Mumford.FrameTransitionScalarCore
public import RequestProject.Mumford.FiniteExteriorBaseChange

/-! Actual top-exterior frame coefficients and their scalar extension.
The ring-level determinant is the genuine basis determinant over the
commutative base, rather than the field-only S6 reference helper.
All three statements derive their coefficients from the actual module map.
Original Cartier/S6 specialization is a separate downstream check. -/

@[expose] public section
noncomputable section

open ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

section ActualExteriorCoordinate

variable {R V W : Type*} [CommRing R]
  [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]
  {n : ℕ}

/-- The transition coefficient in ACTUAL top exterior lines
is precisely the determinant of the true underlying
coefficient-module equivalence in the original integral bases.

No scalar equation or norm naturality is a premise. -/
theorem frameTransitionScalar_exteriorMap_eq_det
    (b : Module.Basis (Fin n) R V)
    (c : Module.Basis (Fin n) R W)
    (u : V ≃ₗ[R] W) :
    frameTransitionScalar (detCoordinate b) (detCoordinate c)
      (exteriorMapEquiv n u) =
    c.det (fun i => u (b i)) := by
  unfold frameTransitionScalar
  rw [detCoordinate_symm_apply]
  simp only [one_smul]
  rw [exteriorMapEquiv_detVector]
  simpa only [detVector, detCoordinate_wedge, Module.Basis.coe_map, Function.comp_def]

end ActualExteriorCoordinate

section FieldTransportOfExteriorScalar

variable {R F K N N' : Type*}
  [CommRing R] [Field F] [Field K]
  [Algebra R F] [Algebra R K]
  [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module R N']
  {n : ℕ}

/-- The ORIGINAL scalar extension of a true R-linear
exterior determinant transition is its image under the
genuine algebra map R→F. -/
theorem exteriorTransition_scalarExtension
    (b : Module.Basis (Fin n) R N)
    (c : Module.Basis (Fin n) R N')
    (u : N ≃ₗ[R] N') :
    frameTransitionScalar
        (detCoordinate (b.baseChange F))
        (detCoordinate (c.baseChange F))
        (exteriorMapEquiv n
          (LinearEquiv.baseChange R F _ _ u)) =
      algebraMap R F
        (frameTransitionScalar (detCoordinate b)
          (detCoordinate c) (exteriorMapEquiv n u)) := by
  rw [frameTransitionScalar_exteriorMap_eq_det,
    frameTransitionScalar_exteriorMap_eq_det]
  have hvec :
      (fun i : Fin n => (LinearEquiv.baseChange R F _ _ u)
        ((b.baseChange F) i)) =
      (fun i : Fin n => (1 : F) ⊗ₜ[R] u (b i)) := by
    funext i
    simp only [Module.Basis.baseChange_apply, LinearEquiv.baseChange_tmul]
  rw [hvec]
  exact basis_det_scalarExtension c (fun i => u (b i))

/-- The genuine original F→K field equivalence carries the
scalar of the actual exterior-frame transition to the
unchanged original K-coefficient algebra, with no
basis-dependent correction or untracked permutation. -/
theorem exteriorTransition_scalarExtension_toK
    (sigma : F ≃+* K)
    (hσ : ∀ r : R, sigma (algebraMap R F r) = algebraMap R K r)
    (b : Module.Basis (Fin n) R N)
    (c : Module.Basis (Fin n) R N')
    (u : N ≃ₗ[R] N') :
    sigma
      (frameTransitionScalar
        (detCoordinate (b.baseChange F))
        (detCoordinate (c.baseChange F))
        (exteriorMapEquiv n (LinearEquiv.baseChange R F _ _ u))) =
    algebraMap R K
      (frameTransitionScalar (detCoordinate b)
        (detCoordinate c) (exteriorMapEquiv n u)) := by
  rw [exteriorTransition_scalarExtension b c u, hσ]

end FieldTransportOfExteriorScalar

end ArithCoh.Mumford.OriginalS6Divisor
