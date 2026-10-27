import GateANativeThetaOriginalSourceBaseChange
import GateANativeThetaOriginalRadicalCoefficientMap
import GateANativeThetaOriginalTauEvaluation
import GateANativeThetaOriginalAnalyticPartial
import Mathlib.RingTheory.TensorProduct.Maps

/-! SOURCE ONLY. The constructed finite-source node point extends to the ALGEBRAIC
scalar tensor product with the full doubled radical integers, using actual
coefficient compatibility. This is not a completed tensor product, a formal
O_Jdouble model, a marked-cover point or canonical E. No full-radical Noetherian
or adic-completeness instance is introduced. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalRadicalNodePoint
open NumberField Iut.LocalConstruct FormalSpectrum
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot ActualOriginalThetaQEvaluationPoints
open GateASourceConstTower.Actual GateANativeThetaCompletedIntegers
open GateANativeThetaSourceCoefficientMap GateANativeThetaOriginalNodeEvaluation
open GateANativeThetaOriginalSourceBaseChange GateANativeThetaOriginalRadicalCoefficientMap
open ActualNativeTateBase GateANodePolynomialForward GateANativeThetaOriginalTauEvaluation
open GateANativeThetaOriginalScalarSpecialization GateANativeThetaOriginalAnalyticPartial
open GateANativeThetaOriginalThetaTransport GateANodeCuspTheta
open scoped TensorProduct
universe u
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (prime : Nat.Primes) [Fact (residueChar (D.V.sectFin w) = prime)]
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (ActualOriginalThetaQEvaluationPoints.K h27 D w)ˣ) (htau : tau ^ 2 = -1)

abbrev FullRing := FullDoubleIntegers D (D.V.sectFin w) prime htwo D.ℓ
abbrev SourceNode := annulusAlgebra (SourceRing h27 D htwo w hb)
  (sourceIdeal h27 D htwo w hb) (sourceParameter h27 D htwo w hb)

/-- The actual O_K(2ell) inclusion in the full original doubled radical integers. -/
def finiteToFull : SourceRing h27 D htwo w hb →+* FullRing h27 D htwo w prime :=
  finiteIntegerMap D (D.V.sectFin w) prime htwo hb ⟨D.ℓ, D.prime.ℓ_prime.pos⟩

local instance fullAlgebra : Algebra (SourceRing h27 D htwo w hb) (FullRing h27 D htwo w prime) :=
  (finiteToFull h27 D htwo w hb prime).toAlgebra
local instance targetAlgebra : Algebra (SourceRing h27 D htwo w hb) (CompletedIntegers prime) :=
  (coefficientMap D (D.V.sectFin w) prime htwo hb (originalLevel h27 D)).toAlgebra

/-- The constructed actual source-node point as an algebra hom, not an assumed point. -/
def sourcePointAlgHom (j : ℕ) : SourceNode h27 D htwo w hb →ₐ[SourceRing h27 D htwo w hb]
    CompletedIntegers prime where
  __ := sourceCompletedNodeEval h27 D htwo w hw hb prime z tau htau j
  commutes' a := by
    change coefficientMap D (D.V.sectFin w) prime htwo hb (originalLevel h27 D)
      (sourceNodeEval h27 D htwo w hw hb z tau htau j (algebraMap (SourceRing h27 D htwo w hb) _ a)) =
      coefficientMap D (D.V.sectFin w) prime htwo hb (originalLevel h27 D) a
    exact congrArg (coefficientMap D (D.V.sectFin w) prime htwo hb (originalLevel h27 D))
      (sourceNodeEval_base h27 D htwo w hw hb z tau htau j a)

/-- Actual full-radical coefficient map agrees on O_K(2ell) by derived compatibility. -/
def fullPointAlgHom : FullRing h27 D htwo w prime →ₐ[SourceRing h27 D htwo w hb]
    CompletedIntegers prime where
  __ := fullCoefficientMap D (D.V.sectFin w) prime htwo D.ℓ
  commutes' a := by
    change fullCoefficientMap D (D.V.sectFin w) prime htwo D.ℓ
      (finiteToFull h27 D htwo w hb prime a) =
        coefficientMap D (D.V.sectFin w) prime htwo hb (originalLevel h27 D) a
    exact finiteIntegerMap_coefficient D (D.V.sectFin w) prime htwo hb ⟨D.ℓ, D.prime.ℓ_prime.pos⟩ a

/-- Honest point of the ALGEBRAIC tensor base change, with no completion of O_Jdouble. -/
def radicalTensorPoint (j : ℕ) :
    (SourceNode h27 D htwo w hb ⊗[SourceRing h27 D htwo w hb] FullRing h27 D htwo w prime) →ₐ[
      SourceRing h27 D htwo w hb] CompletedIntegers prime :=
  Algebra.TensorProduct.lift (sourcePointAlgHom h27 D htwo w hw hb prime z tau htau j)
    (fullPointAlgHom h27 D htwo w hb prime) (fun _ _ => Commute.all _ _)

theorem radicalTensorPoint_source (j : ℕ) (a : SourceNode h27 D htwo w hb) :
    radicalTensorPoint h27 D htwo w hw hb prime z tau htau j (a ⊗ₜ[SourceRing h27 D htwo w hb] 1) =
      sourceCompletedNodeEval h27 D htwo w hw hb prime z tau htau j a := by
  simpa only [radicalTensorPoint, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
    sourcePointAlgHom]

theorem radicalTensorPoint_constants (j : ℕ) (a : FullRing h27 D htwo w prime) :
    radicalTensorPoint h27 D htwo w hw hb prime z tau htau j (1 ⊗ₜ[SourceRing h27 D htwo w hb] a) =
      fullCoefficientMap D (D.V.sectFin w) prime htwo D.ℓ a := by
  simpa only [radicalTensorPoint, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
    fullPointAlgHom]

/-- Assembly: full radical scalar extension retains the EXACT original node evaluation. -/
theorem radicalTensorPoint_original (j : ℕ)
    (a : annulusAlgebra (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
      (parameter D (D.V.sectFin w) htwo hb)) :
    radicalTensorPoint h27 D htwo w hw hb prime z tau htau j
      (sourceNodeBaseChange h27 D htwo w hb a ⊗ₜ[SourceRing h27 D htwo w hb] 1) =
      originalNodeEval h27 D htwo w hw hb prime z tau htau j a := by
  rw [radicalTensorPoint_source]
  exact RingHom.congr_fun (sourceCompletedNodeEval_restrict h27 D htwo w hw hb prime z tau htau j) a

/-- Assemble the checked literal tau evaluation through the actual full-radical scalar point.
This still does not claim the algebraic tensor point is the original marked-cover fibre. -/
theorem radicalTensorPoint_original_tau (j : ℕ) :
    ((radicalTensorPoint h27 D htwo w hw hb prime z tau htau j
      (sourceNodeBaseChange h27 D htwo w hb
        (nodePolynomialMap (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
          (parameter D (D.V.sectFin w) htwo hb)
          (ActualQuadraticThetaDivisor.localEquation D (D.V.sectFin w) htwo hb (-(j : ℤ))))
        ⊗ₜ[SourceRing h27 D htwo w hb] 1) : CompletedIntegers prime) : ℂ_[prime]) =
      GateANativeThetaOriginalEmbeddingBounds.baseFieldMap D (D.V.sectFin w) prime
        (originalTauScalar h27 D htwo w z tau j : ActualOriginalThetaQEvaluationPoints.K h27 D w) := by
  rw [radicalTensorPoint_original]
  exact native_tau_polynomial h27 D htwo w hw hb prime z tau htau j

/-- Assemble the checked original correction product through the SAME full-radical point. -/
theorem radicalTensorPoint_original_correction (j : ℕ) :
    ((radicalTensorPoint h27 D htwo w hw hb prime z tau htau j
      (sourceNodeBaseChange h27 D htwo w hb
        (nodeThetaCorrection (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
          (parameter D (D.V.sectFin w) htwo hb) (parameter_mem D (D.V.sectFin w) htwo hb)
          (twoEll_pos D)) ⊗ₜ[SourceRing h27 D htwo w hb] 1) : CompletedIntegers prime) : ℂ_[prime]) =
      GateAFiniteThetaSourceProduct.analyticCorrection (mappedTate h27 D w hw prime)
        ((mappedUnit h27 D w prime (originalChartUnit h27 D htwo w z tau j))^(2*D.ℓ)) := by
  rw [radicalTensorPoint_original]
  exact evaluatedCorrection_eq_analytic h27 D htwo w hw hb prime z tau htau j

end Iut.SourceFaithful.GateANativeThetaOriginalRadicalNodePoint
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalNodePoint.finiteToFull
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalNodePoint.sourcePointAlgHom
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalNodePoint.fullPointAlgHom
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalNodePoint.radicalTensorPoint
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalNodePoint.radicalTensorPoint_source
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalNodePoint.radicalTensorPoint_constants
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalNodePoint.radicalTensorPoint_original
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalNodePoint.radicalTensorPoint_original_tau
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalNodePoint.radicalTensorPoint_original_correction
