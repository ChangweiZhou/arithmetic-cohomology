module

public import RequestProject.Mumford.OriginalS6SemilinearTwoBasisTransition
public import RequestProject.Mumford.FiniteNormSquareFrameTransitionScalar
public import RequestProject.Mumford.FiniteExteriorBaseChange

/-!
# H12: exact equality of an exterior frame transition and basis determinant

The prior H11 Cartier norm square uses the genuine scalar
  frameTransitionScalar(detCoordinate b, detCoordinate c,
                        exteriorMapEquiv n u)
of an actual R-linear map between top exterior powers of two
finite free coefficient modules. The original S6 K-reference
comparison uses `determinantScalar` of the same coefficient
basis change, transported through F_v ~= K.

This module identifies the FIRST pair without assumptions:

 frameTransitionScalar(detCoordinate b,detCoordinate c,
                       exteriorMapEquiv n u)
    = determinantScalar b c u.

It is proved on the ACTUAL wedge `detVector b` using the
native `exteriorMapEquiv_detVector` and
`detCoordinate_wedge`, not an abstract rank-one
Picard line or norm isomorphism.

The second theorem transports that exact scalar through a
genuine scalar extension R→F, then through a REAL FIELD
equivalence sigma:F~=K:
  sigma(frame scalar over F)
    = algebraMap R K (frame scalar over R).
The only arithmetic hypothesis is the normalization
sigma(algebraMap R F r)=algebraMap R K r, which is already
proved by the original height-one algebra-field equivalence.

Combining with `semilinearTwoBasisTransition` gives the
precise G1.9/H12 basis-scalar bridge whenever the ACTUAL
two original H0 generic comparison maps are coherent.

Remaining original-specific work: establish that coherence
for native `originalOmegaH0ToLocalAlgebraSections` and its
squared analogue and track `localReferenceReindex` signs.

No Lean compilation/Lake/CI. SOURCE CANDIDATES ONLY.
-/

@[expose] public section
noncomputable section

open ArithCoh.SerreLambda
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
    determinantScalar b c u := by
  unfold frameTransitionScalar determinantScalar
  rw [detCoordinate_symm_apply]
  simp only [one_smul]
  rw [exteriorMapEquiv_detVector]
  rw [detCoordinate_wedge]
  rfl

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
  exact basisTransition_scalarExtension b c u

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
