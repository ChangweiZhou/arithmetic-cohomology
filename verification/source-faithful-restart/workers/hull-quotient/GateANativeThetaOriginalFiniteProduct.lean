import GateANativeThetaOriginalCorrectionLimit
import GateANativeThetaOriginalEmbeddingBounds
import Iut.SourceFaithful.Algebra.CorrectionProductKernel

/-! SOURCE ONLY. Literal original fixedell finite products, via the SAME retained
base map and original integer chart. No replacement roots, assumed evaluation,
model binding or inferred native comparison. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalFiniteProduct
open NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints ActualNativeTateBase
open GateANativeThetaSourceIntegerMap GateANativeThetaOriginalMarkedCoordinate
open GateANativeThetaOriginalNodeEvaluation GateANativeThetaOriginalCorrectionLimit
open GateANativeThetaOriginalEmbeddingBounds GateACuspThetaLimit
universe u
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (prime : Nat.Primes) [Fact (residueChar (D.V.sectFin w) = prime)]
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1)

/-- Literal finite correction maps to the original-chart explicit product. -/
theorem evaluatedPartial_eq (j n : ℕ) :
    evaluatedPartial h27 D htwo w hw hb prime z tau htau j n =
      ∏ k ∈ Finset.range n,
        (1 - (baseFieldMap D (D.V.sectFin w) prime (Iut.qrootOf D (D.V.sectFin w)) ^
          (2 * D.ℓ)) ^ (k+1) *
          baseFieldMap D (D.V.sectFin w) prime (fixedChartX h27 D htwo w z tau j) ^ (2 * D.ℓ)) *
        (1 - (baseFieldMap D (D.V.sectFin w) prime (Iut.qrootOf D (D.V.sectFin w)) ^
          (2 * D.ℓ)) ^ (k+2) /
          baseFieldMap D (D.V.sectFin w) prime (fixedChartX h27 D htwo w z tau j) ^ (2 * D.ℓ)) := by
  have hX : ((integerPoint h27 D htwo w hw hb prime z tau htau j 0 :
      GateANativeThetaCompletedIntegers.CompletedIntegers prime) : ℂ_[prime]) =
      baseFieldMap D (D.V.sectFin w) prime (fixedChartX h27 D htwo w z tau j) := by
    exact (baseFieldMap_integer D (D.V.sectFin w) prime
      (fixedChartIntegerX h27 D htwo w z tau htau hw hb j)).symm
  have hY : ((integerPoint h27 D htwo w hw hb prime z tau htau j 1 :
      GateANativeThetaCompletedIntegers.CompletedIntegers prime) : ℂ_[prime]) =
      baseFieldMap D (D.V.sectFin w) prime (fixedChartY h27 D htwo w z tau j) := by
    exact (baseFieldMap_integer D (D.V.sectFin w) prime
      (fixedChartIntegerY h27 D htwo w z tau htau hw hb j)).symm
  have ha : ((originalIntegerMap D (D.V.sectFin w) prime
      (parameter D (D.V.sectFin w) htwo hb) :
      GateANativeThetaCompletedIntegers.CompletedIntegers prime) : ℂ_[prime]) =
      baseFieldMap D (D.V.sectFin w) prime (Iut.qrootOf D (D.V.sectFin w)) :=
    (baseFieldMap_integer D (D.V.sectFin w) prime (parameter D (D.V.sectFin w) htwo hb)).symm
  have hm := GateAKernels.Task5.map_partialCorrection
    ((NormedField.valuation (K := ℂ_[prime])).valuationSubring.subtype)
    (integerPoint h27 D htwo w hw hb prime z tau htau j 0)
    (integerPoint h27 D htwo w hw hb prime z tau htau j 1)
    (originalIntegerMap D (D.V.sectFin w) prime (parameter D (D.V.sectFin w) htwo hb))
    (2 * D.ℓ) n
  change ((partialCorrection
      (integerPoint h27 D htwo w hw hb prime z tau htau j 0)
      (integerPoint h27 D htwo w hw hb prime z tau htau j 1)
      (originalIntegerMap D (D.V.sectFin w) prime (parameter D (D.V.sectFin w) htwo hb))
      (2 * D.ℓ) n : GateANativeThetaCompletedIntegers.CompletedIntegers prime) : ℂ_[prime]) =
    partialCorrection
      ((integerPoint h27 D htwo w hw hb prime z tau htau j 0 :
        GateANativeThetaCompletedIntegers.CompletedIntegers prime) : ℂ_[prime])
      ((integerPoint h27 D htwo w hw hb prime z tau htau j 1 :
        GateANativeThetaCompletedIntegers.CompletedIntegers prime) : ℂ_[prime])
      ((originalIntegerMap D (D.V.sectFin w) prime (parameter D (D.V.sectFin w) htwo hb) :
        GateANativeThetaCompletedIntegers.CompletedIntegers prime) : ℂ_[prime]) (2 * D.ℓ) n at hm
  refine hm.trans ?_
  rw [hX, hY, ha, fixedChartY, map_div₀]
  exact GateAKernels.Task5.partialCorrection_div _ _ _ _

end Iut.SourceFaithful.GateANativeThetaOriginalFiniteProduct
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalFiniteProduct.evaluatedPartial_eq
