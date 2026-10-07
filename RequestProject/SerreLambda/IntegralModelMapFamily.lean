module

public import RequestProject.SerreLambda.IntegralModelDeterminant

/-! Generic coherent transport of a specified integral line equivalence
between two finite models. The middle map remains an abstract parameter in
all coherence proofs; geometric consumers supply the independently constructed
trace map, and must separately identify recomputed geometric maps. -/

@[expose] public section
noncomputable section
universe u v
namespace ArithCoh.SerreLambda
variable {R : Type u} [CommRing R] {K : Type v} [Field K] [Algebra R K]
  [FaithfulSMul R K]
  {C0 C1 D0 D1 : Type u}
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup D0] [Module R D0] [AddCommGroup D1] [Module R D1]
  {δ : C0 →ₗ[R] C1} {ε : D0 →ₗ[R] D1}
  (P : FiniteProjectiveModel R δ) (Q : FiniteProjectiveModel R ε)
  (p0 : IntegralDeterminantData R K P.P0) (p1 : IntegralDeterminantData R K P.P1)
  (q0 : IntegralDeterminantData R K Q.P0) (q1 : IntegralDeterminantData R K Q.P1)
  (e : LambdaLine p0.lattice p1.lattice ≃ₗ[R] LambdaLine q0.lattice q1.lattice)

/-- Transport an actual line map by the original S4 determinant comparisons. -/
def integralModelMapFamily (M : FiniteProjectiveModel R δ) (N : FiniteProjectiveModel R ε)
    (a0 : IntegralDeterminantData R K M.P0) (a1 : IntegralDeterminantData R K M.P1)
    (b0 : IntegralDeterminantData R K N.P0) (b1 : IntegralDeterminantData R K N.P1) :
    LambdaLine a0.lattice a1.lattice ≃ₗ[R] LambdaLine b0.lattice b1.lattice :=
  ((modelDeterminantComparison M P a0 a1 p0 p1).trans e).trans
    (modelDeterminantComparison Q N q0 q1 b0 b1)

theorem integralModelMapFamily_source
    (M M' : FiniteProjectiveModel R δ) (N : FiniteProjectiveModel R ε)
    (a0 : IntegralDeterminantData R K M.P0) (a1 : IntegralDeterminantData R K M.P1)
    (a0' : IntegralDeterminantData R K M'.P0) (a1' : IntegralDeterminantData R K M'.P1)
    (b0 : IntegralDeterminantData R K N.P0) (b1 : IntegralDeterminantData R K N.P1) :
    (modelDeterminantComparison M M' a0 a1 a0' a1').trans
      (integralModelMapFamily P Q p0 p1 q0 q1 e M' N a0' a1' b0 b1) =
    integralModelMapFamily P Q p0 p1 q0 q1 e M N a0 a1 b0 b1 := by
  apply LinearEquiv.ext
  intro x
  have h := congrArg (fun z => z x)
    (modelDeterminantComparison_trans M M' P a0 a1 a0' a1' p0 p1)
  exact congrArg (fun y => modelDeterminantComparison Q N q0 q1 b0 b1 (e y)) h

theorem integralModelMapFamily_target
    (M : FiniteProjectiveModel R δ) (N N' : FiniteProjectiveModel R ε)
    (a0 : IntegralDeterminantData R K M.P0) (a1 : IntegralDeterminantData R K M.P1)
    (b0 : IntegralDeterminantData R K N.P0) (b1 : IntegralDeterminantData R K N.P1)
    (b0' : IntegralDeterminantData R K N'.P0) (b1' : IntegralDeterminantData R K N'.P1) :
    (integralModelMapFamily P Q p0 p1 q0 q1 e M N a0 a1 b0 b1).trans
      (modelDeterminantComparison N N' b0 b1 b0' b1') =
    integralModelMapFamily P Q p0 p1 q0 q1 e M N' a0 a1 b0' b1' := by
  let A := (modelDeterminantComparison M P a0 a1 p0 p1).trans e
  change (A.trans (modelDeterminantComparison Q N q0 q1 b0 b1)).trans
      (modelDeterminantComparison N N' b0 b1 b0' b1') =
    A.trans (modelDeterminantComparison Q N' q0 q1 b0' b1')
  exact (LinearEquiv.trans_assoc A _ _).trans
    (congrArg (fun z => A.trans z)
      (modelDeterminantComparison_trans Q N N' q0 q1 b0 b1 b0' b1'))

theorem integralModelMapFamily_chosen :
    integralModelMapFamily P Q p0 p1 q0 q1 e P Q p0 p1 q0 q1 = e := by
  unfold integralModelMapFamily
  rw [modelDeterminantComparison_refl, modelDeterminantComparison_refl,
    LinearEquiv.refl_trans, LinearEquiv.trans_refl]

end ArithCoh.SerreLambda
