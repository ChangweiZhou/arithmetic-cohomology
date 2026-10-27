import GateANativeThetaOriginalChartContraction
import GateANativeThetaOriginalNodeEvaluation
import GateANativeThetaOriginalEmbeddingBounds

/-! SOURCE ONLY. The actual original fine-chart point composed with the local
contraction into the coarse r^ell node. Its coordinates retain literal v_j and
r^ell/v_j. No global formal/finite-source comparison or markedGamma is inferred. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalCoarseNodePoint
open NumberField Iut.LocalConstruct FormalSpectrum
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot ActualOriginalThetaQEvaluationPoints
open ActualNativeTateBase GateASourceConstTower.Actual GateANativeThetaCompletedIntegers
open GateANativeThetaOriginalChartContraction GateANativeThetaOriginalNodeEvaluation
open GateANativeThetaOriginalMarkedCoordinate GateANativeThetaSourceIntegerMap
open GateANativeThetaOriginalEmbeddingBounds
universe u
variable (h27 : AffOrbicurve.CanLift27.{u})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (prime : Nat.Primes) [Fact (residueChar (D.V.sectFin w) = prime)]
  (z : rootFiber D htwo (D.V.sectFin w)) (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)

def originalCoarsePoint (j : ℕ) (hj : j < D.ℓ) :
    annulusAlgebra (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
      ((parameter D (D.V.sectFin w) htwo hb)^D.ℓ) →+* CompletedIntegers prime :=
  (originalNodeEval h27 D htwo w hw hb prime z tau htau j).comp
    (contractionMap (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
      (parameter D (D.V.sectFin w) htwo hb) D.ℓ j hj)

private theorem scaled_x {F : Type*} [Field F] (r v : F) (hr : r ≠ 0) (j : ℕ) :
    r^j*(v/r^j)=v := by
  exact mul_div_cancel₀ v (pow_ne_zero j hr)

private theorem scaled_y {F : Type*} [Field F] (r v : F) (hr : r ≠ 0)
    (hv : v ≠ 0) (N j : ℕ) (hj : j < N) :
    r^(N-j-1)*(r/(v/r^j))=r^N/v := by
  have he : N-j-1+1+j=N := by omega
  rw [div_div_eq_mul_div, ← mul_div_assoc]
  congr 1
  calc
    r^(N-j-1)*(r*r^j) = (r^(N-j-1)*r)*r^j := (mul_assoc _ _ _).symm
    _ = r^(N-j-1+1+j) := by rw [← pow_succ, ← pow_add]
    _ = r^N := by rw [he]

/-- Exact literal marked representative after contraction, not its ell-th power. -/
theorem originalCoarsePoint_X (j : ℕ) (hj : j < D.ℓ) :
    ((originalCoarsePoint h27 D htwo w hw hb prime z tau htau j hj
      (overlapX (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        ((parameter D (D.V.sectFin w) htwo hb)^D.ℓ)) : CompletedIntegers prime) : ℂ_[prime]) =
      baseFieldMap D (D.V.sectFin w) prime (fixedEllCoordinate h27 D htwo w z tau j : K h27 D w) := by
  change ((originalNodeEval h27 D htwo w hw hb prime z tau htau j
    (contractionMap _ _ _ _ _ _ (overlapX _ _ _)) : CompletedIntegers prime) : ℂ_[prime]) = _
  rw [contractionMap_X, map_mul, map_pow, originalNodeEval_base, originalNodeEval_X]
  change (originalIntegerMap D (D.V.sectFin w) prime (parameter D (D.V.sectFin w) htwo hb) : ℂ_[prime])^j *
    (originalIntegerMap D (D.V.sectFin w) prime (fixedChartIntegerX h27 D htwo w z tau htau hw hb j) : ℂ_[prime]) = _
  rw [← baseFieldMap_integer, ← baseFieldMap_integer, ← map_pow, ← map_mul]
  apply congrArg (baseFieldMap D (D.V.sectFin w) prime)
  change (Iut.qrootOf D (D.V.sectFin w))^j * fixedChartX h27 D htwo w z tau j = _
  rw [fixedChartX]
  exact scaled_x _ _ (by
    have h := markedRoot_norm h27 D htwo w z hw hb
    intro hz
    rw [hz,norm_zero] at h
    exact z.val.ne_zero (norm_eq_zero.mp h)) j

/-- The second actual coarse coordinate is forced by the coarse node relation. -/
theorem originalCoarsePoint_Y (j : ℕ) (hj : j < D.ℓ) :
    ((originalCoarsePoint h27 D htwo w hw hb prime z tau htau j hj
      (overlapY (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        ((parameter D (D.V.sectFin w) htwo hb)^D.ℓ)) : CompletedIntegers prime) : ℂ_[prime]) =
      baseFieldMap D (D.V.sectFin w) prime
        ((Iut.qrootOf D (D.V.sectFin w))^D.ℓ / (fixedEllCoordinate h27 D htwo w z tau j : K h27 D w)) := by
  change ((originalNodeEval h27 D htwo w hw hb prime z tau htau j
    (contractionMap _ _ _ _ _ _ (overlapY _ _ _)) : CompletedIntegers prime) : ℂ_[prime]) = _
  rw [contractionMap_Y, map_mul, map_pow, originalNodeEval_base, originalNodeEval_Y]
  change (originalIntegerMap D (D.V.sectFin w) prime (parameter D (D.V.sectFin w) htwo hb) : ℂ_[prime])^(D.ℓ-j-1) *
    (originalIntegerMap D (D.V.sectFin w) prime (fixedChartIntegerY h27 D htwo w z tau htau hw hb j) : ℂ_[prime]) = _
  rw [← baseFieldMap_integer, ← baseFieldMap_integer, ← map_pow, ← map_mul]
  apply congrArg (baseFieldMap D (D.V.sectFin w) prime)
  change (Iut.qrootOf D (D.V.sectFin w))^(D.ℓ-j-1) * fixedChartY h27 D htwo w z tau j = _
  rw [fixedChartY,fixedChartX]
  exact scaled_y _ _ (by
    have h := markedRoot_norm h27 D htwo w z hw hb
    intro hz
    rw [hz,norm_zero] at h
    exact z.val.ne_zero (norm_eq_zero.mp h))
    (fixedEllCoordinate h27 D htwo w z tau j).ne_zero D.ℓ j hj

end Iut.SourceFaithful.GateANativeThetaOriginalCoarseNodePoint
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalCoarseNodePoint.originalCoarsePoint
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalCoarseNodePoint.originalCoarsePoint_X
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalCoarseNodePoint.originalCoarsePoint_Y
