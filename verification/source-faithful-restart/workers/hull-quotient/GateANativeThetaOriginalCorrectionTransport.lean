import GateANativeThetaOriginalNodeEvaluation
import GateAFiniteThetaCuspMap
import GateANodeCuspTheta

/-!
Source-only immediate consumer of the concrete ORIGINAL fixedell node map.
The actual adic correction/cusp value is transported by the checked uniqueness
kernel. No analytic value or evaluation hom is supplied as a hypothesis.
Product-limit comparison, Euler/monomial signs and original marked-fibre binding
remain separate. This is fixedell, not a new all-level root system.
-/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalCorrectionTransport
open NumberField Iut.LocalConstruct FormalSpectrum
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints
open ActualNativeTateBase GateASourceConstTower.Actual
open GateANativeThetaCompletedIntegers GateANativeThetaSourceIntegerMap
open GateANativeThetaSourceIdeal GateANativeThetaOriginalNodeEvaluation
open GateACuspThetaLimit GateANodeCuspTheta
universe u
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (prime : Nat.Primes) [Fact (residueChar (D.V.sectFin w) = prime)]
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1)

/-- The actual exact image ideal is complete before elaborating correction values. -/
local instance actualImageComplete :
    IsAdicComplete (imageIdeal D (D.V.sectFin w) prime htwo hb (originalLevel h27 D))
      (CompletedIntegers prime) :=
  imageIdeal_adicComplete D (D.V.sectFin w) prime htwo hb (originalLevel h27 D)

theorem targetParameter_mem :
    originalIntegerMap D (D.V.sectFin w) prime (parameter D (D.V.sectFin w) htwo hb) ∈
      imageIdeal D (D.V.sectFin w) prime htwo hb (originalLevel h27 D) :=
  originalIdeal_image_le h27 D htwo w hb prime (originalLevel h27 D)
    (Ideal.mem_map_of_mem _ (parameter_mem D (D.V.sectFin w) htwo hb))

/-- Concrete correction transport; the completed-node map has already been constructed. -/
theorem map_actualCorrection (j : ℕ) :
    originalNodeEval h27 D htwo w hw hb prime z tau htau j
      (nodeThetaCorrection (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb) (parameter_mem D (D.V.sectFin w) htwo hb)
        (twoEll_pos D)) =
      thetaCorrection (imageIdeal D (D.V.sectFin w) prime htwo hb (originalLevel h27 D))
        (integerPoint h27 D htwo w hw hb prime z tau htau j 0)
        (integerPoint h27 D htwo w hw hb prime z tau htau j 1)
        (originalIntegerMap D (D.V.sectFin w) prime (parameter D (D.V.sectFin w) htwo hb))
        (targetParameter_mem h27 D htwo w hb prime) (twoEll_pos D) := by
  letI := (annulus_isAdicRing (Integers D (D.V.sectFin w))
    (maximalIdeal D (D.V.sectFin w)) (parameter D (D.V.sectFin w) htwo hb)
    (maximalIdeal_fg D (D.V.sectFin w))).toIsAdicComplete
  letI := imageIdeal_adicComplete D (D.V.sectFin w) prime htwo hb (originalLevel h27 D)
  simpa only [nodeThetaCorrection, originalNodeEval_X, originalNodeEval_Y,
    originalNodeEval_base] using GateAFiniteThetaCuspMap.map_thetaCorrection
      (annulusIdealOfDefinition (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb))
      (imageIdeal D (D.V.sectFin w) prime htwo hb (originalLevel h27 D))
      (originalNodeEval h27 D htwo w hw hb prime z tau htau j)
      (originalNodeEval_ideal_le h27 D htwo w hw hb prime z tau htau j)
      (overlapX (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb))
      (overlapY (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb))
      (algebraMap (Integers D (D.V.sectFin w)) _ (parameter D (D.V.sectFin w) htwo hb))
      (parameter_mem_node (Integers D (D.V.sectFin w))
        (maximalIdeal D (D.V.sectFin w)) (parameter D (D.V.sectFin w) htwo hb)
        (parameter_mem D (D.V.sectFin w) htwo hb)) (twoEll_pos D)

/-- Literal cusp boundary factors and correction transported by the SAME constructed map. -/
theorem map_actualCusp (j : ℕ) :
    originalNodeEval h27 D htwo w hw hb prime z tau htau j
      (nodeCuspTheta (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb) (parameter_mem D (D.V.sectFin w) htwo hb)
        (twoEll_pos D)) =
      cuspTheta (imageIdeal D (D.V.sectFin w) prime htwo hb (originalLevel h27 D))
        (integerPoint h27 D htwo w hw hb prime z tau htau j 0)
        (integerPoint h27 D htwo w hw hb prime z tau htau j 1)
        (originalIntegerMap D (D.V.sectFin w) prime (parameter D (D.V.sectFin w) htwo hb))
        (targetParameter_mem h27 D htwo w hb prime) (twoEll_pos D) := by
  letI := (annulus_isAdicRing (Integers D (D.V.sectFin w))
    (maximalIdeal D (D.V.sectFin w)) (parameter D (D.V.sectFin w) htwo hb)
    (maximalIdeal_fg D (D.V.sectFin w))).toIsAdicComplete
  letI := imageIdeal_adicComplete D (D.V.sectFin w) prime htwo hb (originalLevel h27 D)
  simpa only [nodeCuspTheta, originalNodeEval_X, originalNodeEval_Y,
    originalNodeEval_base] using GateAFiniteThetaCuspMap.map_cuspTheta
      (annulusIdealOfDefinition (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb))
      (imageIdeal D (D.V.sectFin w) prime htwo hb (originalLevel h27 D))
      (originalNodeEval h27 D htwo w hw hb prime z tau htau j)
      (originalNodeEval_ideal_le h27 D htwo w hw hb prime z tau htau j)
      (overlapX (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb))
      (overlapY (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb))
      (algebraMap (Integers D (D.V.sectFin w)) _ (parameter D (D.V.sectFin w) htwo hb))
      (parameter_mem_node (Integers D (D.V.sectFin w))
        (maximalIdeal D (D.V.sectFin w)) (parameter D (D.V.sectFin w) htwo hb)
        (parameter_mem D (D.V.sectFin w) htwo hb)) (twoEll_pos D)

end Iut.SourceFaithful.GateANativeThetaOriginalCorrectionTransport
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalCorrectionTransport.targetParameter_mem
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalCorrectionTransport.map_actualCorrection
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalCorrectionTransport.map_actualCusp
