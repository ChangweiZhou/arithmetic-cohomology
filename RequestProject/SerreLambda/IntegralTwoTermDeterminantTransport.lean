module

public import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore
public import RequestProject.SerreLambda.IntegralDeterminantLineMaps
public import RequestProject.Arith.TwoTermQuasiIso
public import RequestProject.DRR.LambdaClass
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.Algebra.Module.PUnit

public import RequestProject.SerreLambda.IntegralConeTransportCore
public import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransportData

/-!
# Integral cone splittings and normalized determinant transport

The cone equivalence below is constructed over `R`, from an actual two-term
quasi-isomorphism. Its generic fibre is taken only after the integral splitting
has been retained. No scalar is extracted from a Picard-class equality.

We order the middle cone term as `Q⁰ × P¹`. With this order the graded correction
is `(-1)^(rank P¹ * (rank Q¹ + 1))`. For the identity this exponent is even and
the ordered cone equivalence is a determinant-one shear.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.SerreLambda

open DRR


section RankOneChecks

variable (R : Type*) [CommRing R]

/-- The elementary contractible complex is chain-homotopy equivalent to zero.
This supplies genuine quasi-isomorphisms for the normalization checks. -/
def rankOneContractibleEquiv :
    TwoTermHomotopyEquiv (LinearMap.id : R →ₗ[R] R) (0 : PUnit →ₗ[R] PUnit) where
  hom := { f0 := 0, f1 := 0, comm := by simp }
  inv := { f0 := 0, f1 := 0, comm := by simp }
  homInvId := {
    h := -LinearMap.id
    h0 := by ext x; simp [TwoTermHom.comp, TwoTermHom.id]
    h1 := by ext x; simp [TwoTermHom.comp, TwoTermHom.id] }
  invHomId := {
    h := 0
    h0 := Subsingleton.elim _ _
    h1 := Subsingleton.elim _ _ }

def rankOneProjectionSection : IntegralConeSection (rankOneContractibleEquiv R).hom :=
  ⟨0, Subsingleton.elim _ _⟩

def rankOneInclusionSection : IntegralConeSection (rankOneContractibleEquiv R).inv :=
  ⟨LinearMap.inr R PUnit R, by ext x; simp [coneOut, rankOneContractibleEquiv]⟩

@[simp] theorem rankOneProjectionSplit_apply (p : R) (q : PUnit) :
    orderedIntegralConeSplit (rankOneContractibleEquiv R).hom
      (rankOneContractibleEquiv R).isQuasiIso (rankOneProjectionSection R) (p, q) =
        (0, -p) := by
  simp [orderedIntegralConeSplit, integralConeSplit_apply, coneIn,
    rankOneContractibleEquiv, rankOneProjectionSection]

@[simp] theorem rankOneInclusionSplit_apply (p : PUnit) (q : R) :
    orderedIntegralConeSplit (rankOneContractibleEquiv R).inv
      (rankOneContractibleEquiv R).symm.isQuasiIso (rankOneInclusionSection R) (p, q) =
        (q, 0) := by
  simp [orderedIntegralConeSplit, integralConeSplit_apply, coneIn,
    rankOneContractibleEquiv, rankOneInclusionSection]

variable (K : Type*) [Field K]

/-- The raw inverse cone split for a rank-one identity has scalar `-1`, so
identity normalization cannot be justified by declaring all cone scalars one. -/
theorem rankOne_raw_identity_sign (d : K →ₗ[K] K) :
    determinantScalar (Module.Basis.finTwoProd K) (Module.Basis.finTwoProd K)
      (integralConeSplit (TwoTermHom.id d) (isQuasiIso_id d) (identityConeSection d)) = -1 := by
  simp [determinantScalar, Module.Basis.det_apply, Matrix.det_fin_two,
    Module.Basis.toMatrix_apply, integralConeSplit_apply, coneIn, identityConeSection]

def rankOneRightBasis : Module.Basis (Fin 1) K (K × PUnit) :=
  (Module.Basis.singleton (Fin 1) K).map (LinearEquiv.prodUnique (R := K)).symm

def rankOneLeftBasis : Module.Basis (Fin 1) K (PUnit × K) :=
  (Module.Basis.singleton (Fin 1) K).map (LinearEquiv.uniqueProd (R := K)).symm

/-- The contractible projection has raw scalar `-1`. -/
theorem rankOne_projection_scalar :
    determinantScalar (rankOneRightBasis K) (rankOneLeftBasis K)
      (orderedIntegralConeSplit (rankOneContractibleEquiv K).hom
        (rankOneContractibleEquiv K).isQuasiIso (rankOneProjectionSection K)) = -1 := by
  simp [determinantScalar, Module.Basis.det_apply, Matrix.det_fin_one,
    Module.Basis.toMatrix_apply, rankOneRightBasis, rankOneLeftBasis,
    orderedIntegralConeSplit, integralConeSplit_apply, coneIn,
    rankOneContractibleEquiv, rankOneProjectionSection, LinearEquiv.uniqueProd,
    LinearEquiv.prodUnique]

/-- The contractible inclusion has raw scalar `1`. -/
theorem rankOne_inclusion_scalar :
    determinantScalar (rankOneLeftBasis K) (rankOneRightBasis K)
      (orderedIntegralConeSplit (rankOneContractibleEquiv K).inv
        (rankOneContractibleEquiv K).symm.isQuasiIso (rankOneInclusionSection K)) = 1 := by
  simp [determinantScalar, Module.Basis.det_apply, Matrix.det_fin_one,
    Module.Basis.toMatrix_apply, rankOneRightBasis, rankOneLeftBasis,
    orderedIntegralConeSplit, integralConeSplit_apply, coneIn,
    rankOneContractibleEquiv, rankOneInclusionSection, LinearEquiv.uniqueProd,
    LinearEquiv.prodUnique]

/-- The graded correction sends both directions of the contractible
comparison to scalar one; its projection value is load-bearing. -/
theorem rankOne_projection_normalized :
    (-1 : K) ^ (1 * (0 + 1)) *
      determinantScalar (rankOneRightBasis K) (rankOneLeftBasis K)
        (orderedIntegralConeSplit (rankOneContractibleEquiv K).hom
          (rankOneContractibleEquiv K).isQuasiIso (rankOneProjectionSection K)) = 1 := by
  rw [rankOne_projection_scalar]
  simp

theorem rankOne_inclusion_normalized :
    (-1 : K) ^ (0 * (1 + 1)) *
      determinantScalar (rankOneLeftBasis K) (rankOneRightBasis K)
        (orderedIntegralConeSplit (rankOneContractibleEquiv K).inv
          (rankOneContractibleEquiv K).symm.isQuasiIso (rankOneInclusionSection K)) = 1 := by
  rw [rankOne_inclusion_scalar]
  simp

end RankOneChecks

end ArithCoh.SerreLambda
