import Iut.SourceFaithful.Algebra.UnitBallContinuityKernel
import GateANativeThetaOriginalEmbeddingBounds

/-!
Source-only original consumer of Aristotle's norm-ball continuity kernel.
The map is the SAME base restriction of the retained original closure map.
An actual DVR uniformizer supplies the source neighborhood-basis radius and
its image is proved contracting. No new roots, norm isometry, assumed continuity,
replacement topology, or theta-value naturality premise is introduced.
-/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalEmbeddingContinuity
open NumberField Iut.LocalConstruct ActualNativeTateBase
open GateASourceConstTower.Actual GateANativeThetaOriginalEmbeddingBounds
universe u
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (prime : Nat.Primes) [Fact (residueChar w = prime)]

/-- Actual uniform continuity, using the genuine original DVR and SAME field map. -/
theorem baseFieldMap_uniformContinuous : UniformContinuous (baseFieldMap D w prime) := by
  obtain ⟨pi, hpi⟩ := IsDiscreteValuationRing.exists_irreducible (Integers D w)
  obtain ⟨hpos, hlt⟩ := uniformizer_norm D w hpi
  exact GateAKernels.UnitBallContinuity.uniformContinuous_of_unitBall_bound
    (baseFieldMap D w prime) (baseFieldMap_unitBall D w prime) hpos hlt
    (baseFieldMap_contracts D w prime (pi : Kw D w) hlt)

/-- This continuity is derived, and can transport the original convergent theta series. -/
theorem baseFieldMap_continuous : Continuous (baseFieldMap D w prime) :=
  (baseFieldMap_uniformContinuous D w prime).continuous

end Iut.SourceFaithful.GateANativeThetaOriginalEmbeddingContinuity
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalEmbeddingContinuity.baseFieldMap_uniformContinuous
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalEmbeddingContinuity.baseFieldMap_continuous
