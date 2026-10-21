import GateBCoreLocalization
import Pi1.Orbicurve.CoreCriterion

/-! Apply the existing geometric Noether normalization to the ACTUAL descended
core. The native local x-coordinate is not assumed to descend to Fmod. This
constructs no cover pullback, inertia-fixedness, or whole Gate B diagram. -/
noncomputable section
universe u
namespace Iut.SourceFaithful.GateBGlobalNormalization

/-- The genuine descended core has a finite polynomial normalization. Reuse
`AffOrbicurve.exists_integral_param`; no independent normalization foundation. -/
theorem exists_polynomialNormalization
    (h27 : AffOrbicurve.CanLift27.{u})
    (D : Iut.SourceFaithful.ThetaData h27)
    (S : ActualOriginalAllLogDiagramVerticesCore.CoreDescent h27 D) :
    ∃ f : Polynomial (ActualOriginalAllLogDiagramVerticesFields.WholeField D) →ₐ[
      ActualOriginalAllLogDiagramVerticesFields.WholeField D] S.core.A,
      Function.Injective f ∧ f.toRingHom.IsIntegral :=
  AffOrbicurve.exists_integral_param S.core

end Iut.SourceFaithful.GateBGlobalNormalization
#print axioms Iut.SourceFaithful.GateBGlobalNormalization.exists_polynomialNormalization
