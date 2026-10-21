import LocalTemperedPointComparison
import ActualOriginalThetaConstructedMarkedPath

/-!
# A complete arithmetic section at the constructed rational tempered endpoint

The residue is the original constructed normalization residue, and the
finite-etale path is chosen from exists_constructed_marked_path with its
constructed native constants. The rational tempered action restricts to the
previously proved actual finite-etale evaluation action. After that original
finite-etale path and the unchanged native comparison/restriction, it is a
continuous right inverse of the resulting arithmetic projection.

This projection has domain the rational-point tempered fibre automorphism
group, NOT the pinned generic PiX. No tempered basepoint path is assumed or
constructed, and no generic tempered arithmetic projection or GateA completion
is claimed. The finite-etale path occurs only AFTER pointComparison.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.LocalTemperedPointSection
open NumberField CategoryTheory Iut.Anabelian Pi1.Orbifold
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaResidueFibres
open ActualOriginalThetaResiduePaths ActualOriginalThetaResidueConstruction
open ActualOriginalThetaConstantRestriction ActualOriginalThetaConstantCoverPath
open ActualOriginalThetaConstructedMarkedPath LocalTemperedNativePoint
open LocalTemperedPointComparison

variable (h27 : AffOrbicurve.CanLift27.{0})
variable (D : Iut.SourceFaithful.ThetaData h27) (w : Index h27 D)

/-- The original rational-endpoint comparison is continuous in the full
actual fibre-automorphism topologies. -/
theorem pointComparison_continuous (e : RationalEvaluationPoint h27 D w) :
    Continuous (pointComparison h27 D w e) := by
  letI : Algebra (Base h27 D w) (Closure h27 D w) :=
    (ActualLocalFieldRealization.completionEmbedding
      (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toAlgebra
  letI := pointBaseAlgebra h27 D w e
  letI := pointClosureAlgebra h27 D w e
  letI := basePointClosureTower h27 D w e
  letI := pointBaseClosureTower h27 D w e
  unfold pointComparison
  apply TemperedFundamentalGroups.continuous_temperedToEtale

variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)

/-- Arithmetic projection at the actual rational endpoint: original
finite-etale restriction, actual marked path, original comparison, and
independently constructed constants restriction, in that order. -/
def pointArithmetic
    (gamma : GeometricPath h27 D w htwo hw z j
      (originalPointResidue h27 D w htwo hw z j)) :
    FibreAut (originalPointFibre h27 D w htwo hw z j) →* GK h27 D w :=
  (restriction h27 D w).comp ((nativeComparison h27 D w).comp
    ((pathTransport h27 D w htwo hw z j
      (originalPointResidue h27 D w htwo hw z j) gamma).comp
      (pointComparison h27 D w
        (nativeEvaluation h27 D w htwo hw z j
          (originalPointResidue h27 D w htwo hw z j)))))

/-- No continuity premise is added to the arithmetic projection. -/
theorem pointArithmetic_continuous
    (gamma : GeometricPath h27 D w htwo hw z j
      (originalPointResidue h27 D w htwo hw z j)) :
    Continuous (pointArithmetic h27 D w htwo hw z j gamma) :=
  (restriction_continuous h27 D w).comp
    ((nativeComparison_continuous h27 D w).comp
      ((pathTransport_continuous h27 D w htwo hw z j
        (originalPointResidue h27 D w htwo hw z j) gamma).comp
        (pointComparison_continuous h27 D w _)))

/-- The SAME rational action yields the already constructed actual etale
decomposition, before any arithmetic section identity is invoked. -/
theorem pointArithmetic_action
    (gamma : GeometricPath h27 D w htwo hw z j
      (originalPointResidue h27 D w htwo hw z j))
    (sigma : GK h27 D w) :
    pointArithmetic h27 D w htwo hw z j gamma
      (originalPointAction h27 D w htwo hw z j sigma) =
        restriction h27 D w
          (etaleDecomposition h27 D w htwo hw z j
            (originalPointResidue h27 D w htwo hw z j) gamma sigma) := by
  change restriction h27 D w (nativeComparison h27 D w
    (pathTransport h27 D w htwo hw z j
      (originalPointResidue h27 D w htwo hw z j) gamma
      (pointComparison h27 D w
        (nativeEvaluation h27 D w htwo hw z j
          (originalPointResidue h27 D w htwo hw z j))
        (originalPointAction h27 D w htwo hw z j sigma)))) = _
  rw [originalPointComparison_action]
  rfl

/-- A continuous surjective arithmetic projection with a continuous actual
GK right inverse at the original CONSTRUCTED rational tempered endpoint.
No residue, path, pointing, ArithmeticProjection, or section is an input. -/
theorem exists_original_point_arithmetic_section :
    ∃ gamma : GeometricPath h27 D w htwo hw z j
        (originalPointResidue h27 D w htwo hw z j),
      IsNativeConstantPointed h27 D w htwo hw z j
          (originalPointResidue h27 D w htwo hw z j) gamma (constructedData h27 D w) ∧
      Continuous (pointArithmetic h27 D w htwo hw z j gamma) ∧
      Continuous (originalPointAction h27 D w htwo hw z j) ∧
      (pointArithmetic h27 D w htwo hw z j gamma).comp
          (originalPointAction h27 D w htwo hw z j) = MonoidHom.id _ ∧
      Function.Surjective (pointArithmetic h27 D w htwo hw z j gamma) := by
  obtain ⟨gamma,hpoint,hsquare⟩ :=
    exists_constructed_marked_path h27 D w htwo hw z j
  have hright :
      (pointArithmetic h27 D w htwo hw z j gamma).comp
        (originalPointAction h27 D w htwo hw z j) = MonoidHom.id _ := by
    apply MonoidHom.ext
    intro sigma
    change pointArithmetic h27 D w htwo hw z j gamma
      (originalPointAction h27 D w htwo hw z j sigma) = sigma
    rw [pointArithmetic_action]
    exact congrArg (fun f : GK h27 D w →* GK h27 D w => f sigma) hsquare
  refine ⟨gamma,hpoint,pointArithmetic_continuous h27 D w htwo hw z j gamma,
    originalPointAction_continuous h27 D w htwo hw z j,hright,?_⟩
  intro sigma
  exact ⟨originalPointAction h27 D w htwo hw z j sigma,
    congrArg (fun f : GK h27 D w →* GK h27 D w => f sigma) hright⟩

end Iut.SourceFaithful.LocalTemperedPointSection

#print axioms Iut.SourceFaithful.LocalTemperedPointSection.pointComparison_continuous
#print axioms Iut.SourceFaithful.LocalTemperedPointSection.pointArithmetic
#print axioms Iut.SourceFaithful.LocalTemperedPointSection.pointArithmetic_continuous
#print axioms Iut.SourceFaithful.LocalTemperedPointSection.pointArithmetic_action
#print axioms Iut.SourceFaithful.LocalTemperedPointSection.exists_original_point_arithmetic_section
