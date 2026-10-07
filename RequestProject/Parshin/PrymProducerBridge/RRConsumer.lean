import RequestProject.Parshin.PrymProducerBridge.IntegralProducer
import RequestProject.Parshin.PrymProducerBridge.FractionalProducer
import RequestProject.Parshin.PrymCorrelatedPacket.PetriTarget

/-!
# The corrected RR consumer on geometric determinant producers

The bicanonical and twisted coefficient sheaves are constructed from the
actual adjunction line. Their finite determinant lattices now come from S6.
Metrics on those coordinates, the root family, Deligne pairing lines, and
individual arithmetic RR comparisons are still separate geometric inputs.
The final packet identity is derived from the individual RR equalities; it
is not supplied as a hypothesis. The one-sided Petri estimate remains open.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField AlgebraicGeometry
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Parshin.PrymProducerBridge

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

/-- The finite bicanonical determinant is produced from the actual sheaf.
The supplied metric measures the generic coordinate one in that producer. -/
def bicanonicalFractionalLine (metric : InfinitePlace K → ℝ) :
    MetrizedFractionalLine K :=
  arithmeticLambdaFractionalLine C (bicanonicalCoefficient C)
    (bicanonicalCoefficient_locallyRankOne C) metric

/-- The finite determinant of an actual adjunction-line twist. A root
property of the supplied coefficient line is not assigned by this adapter. -/
def rootFractionalLine (η : C.X.Modules) (hη : LocallyRankOne η)
    (metric : InfinitePlace K → ℝ) : MetrizedFractionalLine K :=
  arithmeticLambdaFractionalLine C (rootCoefficient C η)
    (rootCoefficient_locallyRankOne C η hη) metric

variable (η : Fin 63 → C.X.Modules) (hη : ∀ i, LocallyRankOne (η i))
  (targetMetric : InfinitePlace K → ℝ)
  (rootMetric : Fin 63 → InfinitePlace K → ℝ)

/-- The fractional packet retains all actual integral determinant lattices,
including the degree-one part of each geometric finite model. -/
def prymFractionalPacket : MetrizedFractionalLine K :=
  PrymAdelicPacket.fractionalPacket (bicanonicalFractionalLine C targetMetric)
    (fun i => rootFractionalLine C (η i) (hη i) (rootMetric i))

theorem prymFractionalPacket_lattice :
    (prymFractionalPacket C η hη targetMetric rootMetric).lattice =
      invertibleFractional (integralPacketLattice
        (arithmeticLambdaLattice C (bicanonicalCoefficient C)
          (bicanonicalCoefficient_locallyRankOne C))
        (fun i => arithmeticLambdaLattice C (rootCoefficient C (η i))
          (rootCoefficient_locallyRankOne C (η i) (hη i)))) :=
  arithmetic_packet_lattice C (bicanonicalCoefficient C)
    (bicanonicalCoefficient_locallyRankOne C)
    (fun i => rootCoefficient C (η i))
    (fun i => rootCoefficient_locallyRankOne C (η i) (hη i))
    targetMetric rootMetric

variable (verticalLines : Fin 63 → MetrizedFractionalLine K)
  (constantLine errorTarget : MetrizedFractionalLine K)
  (errorRootLines : Fin 63 → MetrizedFractionalLine K)

/-- The full corrected line with actual geometric determinant lattices.
The pairing, constant, and RR error lines are retained as supplied inputs. -/
def prymCorrectedLine : MetrizedFractionalLine K :=
  PrymCorrelatedPacket.correctedLine (bicanonicalFractionalLine C targetMetric)
    (fun i => rootFractionalLine C (η i) (hη i) (rootMetric i))
    verticalLines constantLine errorTarget errorRootLines

theorem prymCorrectedLine_lattice :
    (prymCorrectedLine C η hη targetMetric rootMetric verticalLines
      constantLine errorTarget errorRootLines).lattice =
      (invertibleFractional (integralPacketLattice
        (arithmeticLambdaLattice C (bicanonicalCoefficient C)
          (bicanonicalCoefficient_locallyRankOne C))
        (fun i => arithmeticLambdaLattice C (rootCoefficient C (η i))
          (rootCoefficient_locallyRankOne C (η i) (hη i))))) ^ 12 *
        (∏ i, (verticalLines i).lattice) ^ 36 * constantLine.lattice ^ 315 *
        (errorTarget.lattice⁻¹) ^ 63 * (∏ i, (errorRootLines i).lattice) ^ 6 := by
  rw [prymCorrectedLine, PrymCorrelatedPacket.correctedLine_lattice]
  rw [← prymFractionalPacket, prymFractionalPacket_lattice]

/-- Each correction contributes to the metric in the same powers as its
finite lattice. No degree-one, constant, or error metric is discarded. -/
theorem prymCorrectedLine_logMetric (w : InfinitePlace K) :
    (prymCorrectedLine C η hη targetMetric rootMetric verticalLines
      constantLine errorTarget errorRootLines).logMetric w =
      12 * (prymFractionalPacket C η hη targetMetric rootMetric).logMetric w +
        36 * (∑ i, (verticalLines i).logMetric w) +
        315 * constantLine.logMetric w - 63 * errorTarget.logMetric w +
        6 * (∑ i, (errorRootLines i).logMetric w) :=
  PrymCorrelatedPacket.correctedLine_logMetric _ _ _ _ _ _ w

variable (W D : ℝ)
  (hTarget : 12 * (bicanonicalFractionalLine C targetMetric).degree =
    13 * W + D + constantLine.degree + errorTarget.degree)
  (hRoots : ∀ i, 12 * (rootFractionalLine C (η i) (hη i) (rootMetric i)).degree =
    W + D + 6 * (verticalLines i).degree + constantLine.degree + (errorRootLines i).degree)

include hTarget hRoots in
/-- Individual arithmetic RR comparisons, if supplied for these actual
producer lines, give the corrected packet identity by cancellation. -/
theorem prymCorrectedLine_RR_degree :
    (prymCorrectedLine C η hη targetMetric rootMetric verticalLines
      constantLine errorTarget errorRootLines).degree = 441 * W - 315 * D :=
  PrymCorrelatedPacket.correctedLine_RR_degree _ _ _ _ _ _ W D hTarget hRoots

include hTarget hRoots in
theorem prymCorrectedLine_height_iff (H : ℝ) :
    W ≤ 3 * D + H ↔
      (prymCorrectedLine C η hη targetMetric rootMetric verticalLines
        constantLine errorTarget errorRootLines).degree ≤ 1008 * D + 441 * H :=
  PrymCorrelatedPacket.integral_height_iff _ W D H
    (prymCorrectedLine_RR_degree C η hη targetMetric rootMetric verticalLines
      constantLine errorTarget errorRootLines W D hTarget hRoots)

/-- The precise outstanding common-section estimate, now on the actual
finite producer, is sufficient for the arithmetic height conclusion. -/
theorem prymCorrectedLine_section_consumer
    (P delta : MetrizedFractionalLine K) {s : K} (hs : s ≠ 0)
    (D₀ D₁ H : ℝ) (hDelta : delta.degree = D₀ + D₁)
    (hTarget' : 12 * (bicanonicalFractionalLine C targetMetric).degree =
      13 * W + (D₀ + D₁) + constantLine.degree + errorTarget.degree)
    (hRoots' : ∀ i, 12 * (rootFractionalLine C (η i) (hη i) (rootMetric i)).degree =
      W + (D₀ + D₁) + 6 * (verticalLines i).degree + constantLine.degree +
        (errorRootLines i).degree)
    (hCost : PrymCorrelatedPacket.combinedPetriCost
      (prymCorrectedLine C η hη targetMetric rootMetric verticalLines
        constantLine errorTarget errorRootLines) P delta s D₁ ≤ 2 * D₀ + (3 / 4 : ℝ) * H) :
    W ≤ 3 * (D₀ + D₁) + H :=
  PrymCorrelatedPacket.combined_section_height_consumer _ P delta hs W D₀ D₁ H hDelta
    (prymCorrectedLine_RR_degree C η hη targetMetric rootMetric verticalLines
      constantLine errorTarget errorRootLines W (D₀ + D₁) hTarget' hRoots') hCost

end ArithCoh.Parshin.PrymProducerBridge
