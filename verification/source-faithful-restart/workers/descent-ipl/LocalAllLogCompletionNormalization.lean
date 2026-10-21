import LocalAllLogCompletionRamification
import ActualSourceCommonNormalization

/-!
# Discharging the original completion-degree normalization input

Specialization uses the original `ModField D`, every original `ModFiber D p`,
and its exact stored residue-characteristic proof, hence `padicAlgebra w.property`.
No different completion or scalar action is introduced. The conditional
normalization results now have corresponding unconditional theorem statements.

DRAFT: not yet checked; shared compiler slot remains with root.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.LocalAllLogCompletionNormalization
open NumberField Iut.LocalConstruct
open ActualInitialThetaSourcePacket ActualInitialThetaGaussianPilot ActualInitialThetaWeightedPower
open LocalAllLogCompletionRamification

/-- The exact ordinary upstream input is now derived, preserving its original
quantifiers and Qp algebra action. -/
theorem finiteCompletionDegreeFormula (D : Iut.InitialThetaData.{u}) :
    ActualSourceCommonNormalization.Conditional.FiniteCompletionDegreeFormula D := by
  intro p w
  letI : Fact (p : ℕ).Prime := ⟨p.property⟩
  exact completion_degree_eq_localDeg w.val w.property

/-- The sum of original completion dimensions equals the original global degree. -/
theorem baseDegreeSum_eq_global (D : Iut.InitialThetaData.{u}) (p : Nat.Primes) :
    baseDegreeSum D p = Module.finrank ℚ (ModField D) :=
  ActualSourceCommonNormalization.Conditional.baseDegreeSum_eq_global D p
    (finiteCompletionDegreeFormula D)

/-- Exact finite common-power formula without an added degree premise. -/
theorem commonPower_eq_global (D : Iut.InitialThetaData.{u}) (p : Nat.Primes)
    (i : GaussianLabel D) :
    commonPower D p i =
      ActualSourceDeterminantWeights.sourceDenominator p (chosen D p i) *
        Module.finrank ℚ (ModField D) ^ (i.val + 1) :=
  ActualSourceCommonNormalization.Conditional.commonPower_eq_global D p i
    (finiteCompletionDegreeFormula D)

/-- The same global-degree factor in the actual finite and archimedean formulas.
This does not equate their remaining denominators or supply q compatibility. -/
theorem finite_arch_common_degree_factor (D : Iut.InitialThetaData.{u}) (p : Nat.Primes)
    (i : GaussianLabel D) :
    commonPower D p i * ActualInitialThetaWeightedArchLines.sourceDenominator D i =
      ActualSourceCommonNormalization.Arch.commonPower D i *
        ActualSourceDeterminantWeights.sourceDenominator p (chosen D p i) :=
  ActualSourceCommonNormalization.Conditional.finite_arch_common_degree_factor D p i
    (finiteCompletionDegreeFormula D)

end Iut.SourceFaithful.LocalAllLogCompletionNormalization

#print axioms Iut.SourceFaithful.LocalAllLogCompletionNormalization.finiteCompletionDegreeFormula
#print axioms Iut.SourceFaithful.LocalAllLogCompletionNormalization.baseDegreeSum_eq_global
#print axioms Iut.SourceFaithful.LocalAllLogCompletionNormalization.commonPower_eq_global
#print axioms Iut.SourceFaithful.LocalAllLogCompletionNormalization.finite_arch_common_degree_factor
