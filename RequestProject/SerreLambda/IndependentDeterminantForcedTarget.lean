module

public import RequestProject.SerreLambda.IndependentDeterminantShearComparison

/-!
# Reuse of the checked full determinant-map comparison on the forced target

The existing direct-map theorem supplies the square-zero comparison. Only the
literal forced-target basis identification is needed here; no general scalar
composition or determinant construction is repeated.
-/
@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.SerreLambda
open ArithCoh.DRR

variable {R K M N : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The forced original map is the existing identity-induced basis change
from its transported determinant data to the independent target data. -/
theorem integralDeterminantDataEquiv_eq_forcedTargetBasisChange
    (p : IntegralDeterminantData R K M) (q : IntegralDeterminantData R K N)
    (f : M ≃ₗ[R] N) :
    integralDeterminantDataEquiv p q f =
      integralDeterminantDataBasisChange (p.pullback f.symm) q := by
  have hb : ((p.pullback f.symm).basis : Fin p.rank → K ⊗[R] N) =
      (fun i : Fin p.rank => baseChangeEquiv (K := K) f (p.basis i)) := by
    funext i
    change (p.basis.map (baseChangeEquiv (K := K) f)) i = _
    exact Module.Basis.map_apply p.basis (baseChangeEquiv (K := K) f) i
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  calc
    _ = (integralDeterminantDataEquivTargetBasis p q f).det
        (fun i => baseChangeEquiv (K := K) f (p.basis i)) * (x : K) :=
      integralDeterminantDataEquiv_apply p q f x
    _ = (integralDeterminantDataEquivTargetBasis p q f).det
        (p.pullback f.symm).basis * (x : K) :=
      congrArg (fun v : Fin p.rank → K ⊗[R] N =>
        (integralDeterminantDataEquivTargetBasis p q f).det v * (x : K)) hb.symm
    _ = _ := (integralDeterminantDataBasisChange_apply (p.pullback f.symm) q x).symm

variable [IsDomain R] [IsDedekindDomain R] [IsFractionRing R K] [Module.Finite R M]

/-- Direct specialization of the checked full-map square-zero theorem.
The independently chosen target lattice and original discrepancy are retained. -/
theorem integralDeterminantDataEquiv_eq_forcedTarget_of_squareZero
    (p : IntegralDeterminantData R K M) (q : IntegralDeterminantData R K N)
    (e f : M ≃ₗ[R] N)
    (hs : (f.symm.toLinearMap.comp (e.toLinearMap - f.toLinearMap)).comp
      (f.symm.toLinearMap.comp (e.toLinearMap - f.toLinearMap)) = 0) :
    integralDeterminantDataEquiv p q e =
      integralDeterminantDataBasisChange (p.pullback f.symm) q :=
  (integralDeterminantDataEquiv_eq_of_squareZero_discrepancy p q e f hs).trans
    (integralDeterminantDataEquiv_eq_forcedTargetBasisChange p q f)

end ArithCoh.SerreLambda
