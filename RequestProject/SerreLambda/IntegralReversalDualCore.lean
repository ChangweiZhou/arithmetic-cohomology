module

public import RequestProject.SerreLambda.IntegralActualDualCore
public import RequestProject.DRR.ReversedDualCore

@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.SerreLambda
open DRR

section Reversal

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]

/-- Ordinary bidual evaluation, expressed in the inverse-lattice coordinates
of the dual determinant. -/
def determinantBidualEvaluation (I : (Submodule R K)ˣ) :
    I ≃ₗ[R] Module.Dual R (I⁻¹ : (Submodule R K)ˣ) :=
  (Module.evalEquiv R I).trans (inverseLatticeDual I).dualMap

@[simp] theorem determinantBidualEvaluation_apply (I : (Submodule R K)ˣ)
    (x : ↥(I : Submodule R K)) (y : ↥((I⁻¹ : (Submodule R K)ˣ) : Submodule R K)) :
    determinantBidualEvaluation I x y = inverseLatticeDual I y x := rfl

/-- The ungraded reversal-dual map on tensor determinant lines: interchange
the two tensor factors, identify the first by dual evaluation, and evaluate
the second into its bidual. -/
def lambdaReversalDualRaw (I0 I1 : (Submodule R K)ˣ) :
    LambdaLine I0 I1 ≃ₗ[R] LambdaLine I1⁻¹ I0⁻¹ :=
  (TensorProduct.comm R I0 (Module.Dual R I1)).trans
    (TensorProduct.congr (inverseLatticeDual I1).symm (determinantBidualEvaluation I0))

/-- Pure tensors fix the precise normalization of the ungraded evaluation map. -/
@[simp] theorem lambdaReversalDualRaw_tmul (I0 I1 : (Submodule R K)ˣ)
    (x : ↥(I0 : Submodule R K)) (φ : Module.Dual R I1) :
    lambdaReversalDualRaw I0 I1 (x ⊗ₜ[R] φ) =
      (inverseLatticeDual I1).symm φ ⊗ₜ[R] determinantBidualEvaluation I0 x := by
  simp [lambdaReversalDualRaw]

end Reversal

section Complex

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {P0 P1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [Module.Finite R P0] [Module.Projective R P0]
  [Module.Finite R P1] [Module.Projective R P1]

/-- The determinant line of the indicated two-term complex with its integral
determinant data. The differential fixes which complex the line belongs to. -/
abbrev IntegralLambdaLine (p0 : IntegralDeterminantData R K P0)
    (p1 : IntegralDeterminantData R K P1) (_d : P0 →ₗ[R] P1) :=
  LambdaLine p0.lattice p1.lattice

/-- The actual generic rank of the differential, rather than a sign supplied
as extra data. It counts the contractible summand after generic splitting. -/
def genericDifferentialRank (d : P0 →ₗ[R] P1) : ℕ :=
  Module.finrank K (LinearMap.range (d.baseChange K))

@[simp] theorem genericDifferentialRank_zero :
    genericDifferentialRank (K := K) (0 : P0 →ₗ[R] P1) = 0 := by
  simp [genericDifferentialRank]

/-- The ungraded evaluation map associated to a two-term complex. This map
alone is not compatible with negative-transpose acyclic stabilization. -/
def integralDualDeterminantRaw (p0 : IntegralDeterminantData R K P0)
    (p1 : IntegralDeterminantData R K P1) (d : P0 →ₗ[R] P1) :
    IntegralLambdaLine p0 p1 d ≃ₗ[R]
      IntegralLambdaLine p1.dual p0.dual (dualD d) :=
  lambdaReversalDualRaw p0.lattice p1.lattice

/-- The differential-rank corrected reversal-dual map. Its sign is forced by
the split harmonic-plus-acyclic calculation with the zero-differential raw
evaluation map as anchor. General quasi-isomorphism naturality remains a
separate proof obligation. -/
def integralDualDeterminant (p0 : IntegralDeterminantData R K P0)
    (p1 : IntegralDeterminantData R K P1) (d : P0 →ₗ[R] P1) :
    IntegralLambdaLine p0 p1 d ≃ₗ[R]
      IntegralLambdaLine p1.dual p0.dual (dualD d) :=
  (integralDualDeterminantRaw p0 p1 d).trans
    (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ genericDifferentialRank (K := K) d))

@[simp] theorem integralDualDeterminant_apply (p0 : IntegralDeterminantData R K P0)
    (p1 : IntegralDeterminantData R K P1) (d : P0 →ₗ[R] P1)
    (x : IntegralLambdaLine p0 p1 d) :
    integralDualDeterminant p0 p1 d x =
      ((-1 : Rˣ) ^ genericDifferentialRank (K := K) d) •
        integralDualDeterminantRaw p0 p1 d x := rfl

@[simp] theorem integralDualDeterminant_tmul (p0 : IntegralDeterminantData R K P0)
    (p1 : IntegralDeterminantData R K P1) (d : P0 →ₗ[R] P1)
    (x : ↥(p0.lattice : Submodule R K)) (φ : Module.Dual R p1.lattice) :
    integralDualDeterminant p0 p1 d (x ⊗ₜ[R] φ) =
      ((-1 : Rˣ) ^ genericDifferentialRank (K := K) d) •
        (p1.dualEquiv.symm φ ⊗ₜ[R] determinantBidualEvaluation p0.lattice x) := by
  rw [integralDualDeterminant_apply]
  congr 1

/-- With zero differential, including complexes concentrated in either
single degree, the fixed ordinary evaluation normalization is unchanged. -/
@[simp] theorem integralDualDeterminant_zero (p0 : IntegralDeterminantData R K P0)
    (p1 : IntegralDeterminantData R K P1) :
    integralDualDeterminant p0 p1 (0 : P0 →ₗ[R] P1) =
      integralDualDeterminantRaw p0 p1 0 := by
  apply LinearEquiv.ext
  intro x
  simp only [integralDualDeterminant_apply, genericDifferentialRank_zero, pow_zero, one_smul]

/-- For an invertible differential, the correction counts the full generic
rank of its target. In particular, a rank-one acyclic pair contributes `-1`. -/
theorem genericDifferentialRank_equiv (p1 : IntegralDeterminantData R K P1)
    (e : P0 ≃ₗ[R] P1) :
    genericDifferentialRank (K := K) e.toLinearMap = p1.rank := by
  have he : e.toLinearMap.baseChange K = (baseChangeEquiv (K := K) e).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro k x
    rfl
  rw [genericDifferentialRank, he, LinearEquiv.range, finrank_top,
    Module.finrank_eq_card_basis p1.basis, Fintype.card_fin]

/-- The corrected actual line map is the negative of raw evaluation on every
rank-one acyclic complex, not merely on a chosen unit differential. -/
theorem integralDualDeterminant_rankOneAcyclic
    (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
    (e : P0 ≃ₗ[R] P1) (h1 : p1.rank = 1)
    (x : IntegralLambdaLine p0 p1 e.toLinearMap) :
    integralDualDeterminant p0 p1 e.toLinearMap x =
      -integralDualDeterminantRaw p0 p1 e.toLinearMap x := by
  rw [integralDualDeterminant_apply, genericDifferentialRank_equiv p1 e, h1]
  simp only [pow_one, Units.smul_def, Units.val_neg, Units.val_one]
  change (-1 : R) • integralDualDeterminantRaw p0 p1 e.toLinearMap x =
    -integralDualDeterminantRaw p0 p1 e.toLinearMap x
  exact neg_one_smul R (integralDualDeterminantRaw p0 p1 e.toLinearMap x)

omit [Module.Finite R P1] [Module.Projective R P1] in
/-- The generic comparison uses the actual negative-transpose differential;
its sign is verified by evaluation on integral generators. -/
@[simp] theorem integralDualBaseChange_dualD (d : P0 →ₗ[R] P1)
    (φ : Module.Dual R P1) (x : P0) :
    integralDualBaseChange (R := R) (K := K) P0 (1 ⊗ₜ[R] dualD d φ) (1 ⊗ₜ[R] x) =
      -(algebraMap R K (φ (d x))) := by
  simp

end Complex

end ArithCoh.SerreLambda
